/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Composition
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation

/-!
# Fixed-program slices of exclusive-or circuits

A ternary parity operation commutes with XOR and preserves both Boolean constants. Applying
it to three runs of the same circuit gives a fourth run. This argument on evaluations needs
neither a coefficient representation for the circuit nor a serializer for the target programs.
-/

namespace Cslib.Circuits.XorEvaluator

local notation "XB" => Signature.mk (Option Bool) (fun o => Option.elim o 2 (fun _ => 0))
local notation "NB" => Signature.mk Unit (fun _ => 2)
local notation "NAND" => (fun (_ : Unit) (v : Fin 2 → Bool) => !(v 0 && v 1))

/-- **Gate values for exclusive-or with constants.** In a Boolean straight-line circuit,
$\mathrm{none}$ denotes the two-input XOR gate: it returns one precisely when its inputs
are different. A symbol $\mathrm{some}(b)$ for a bit $b$ reads no wires and returns $b$.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
Exercise 5.10, pp. 212–213, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. -/
@[expose] public def xorWithConstants : Interpretation XB Bool
  | none, v => v (0 : Fin 2) ^^ v (1 : Fin 2)
  | some b, _ => b

private def three : Interpretation XB (Fin 3 → Bool) :=
  fun op v k => xorWithConstants op (fun i => v i k)

private def parity (v : Fin 3 → Bool) := v 0 ^^ v 1 ^^ v 2

private def parityMap : Homomorphism three xorWithConstants where
  map := parity
  homomorphic op v := by
    cases op with
    | none =>
      let w : Fin 2 → Fin 3 → Bool := v
      change ((w 0 0 ^^ w 1 0) ^^ (w 0 1 ^^ w 1 1) ^^ (w 0 2 ^^ w 1 2)) =
        ((w 0 0 ^^ w 0 1 ^^ w 0 2) ^^ (w 1 0 ^^ w 1 1 ^^ w 1 2))
      simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]
    | some b => cases b <;> rfl

private def project (k : Fin 3) : Homomorphism three xorWithConstants :=
  ⟨fun v => v k, fun _ _ => rfl⟩

private theorem ternary {n m : ℕ} (c : Circuit XB n m) (o : Fin m) (x y z : Fin n → Bool) :
    (c.eval xorWithConstants x o ^^ c.eval xorWithConstants y o ^^ c.eval xorWithConstants z o) =
      c.eval xorWithConstants (fun i => x i ^^ y i ^^ z i) o := by
  let v := fun i => ![x i, y i, z i]
  have pj (k : Fin 3) : c.eval three v o k = c.eval xorWithConstants (fun i => v i k) o :=
    congrFun (c.map_eval (project k) v) o
  have hp := congrFun (c.map_eval parityMap v) o
  change (c.eval three v o 0 ^^ c.eval three v o 1 ^^ c.eval three v o 2) = _ at hp
  rw [pj, pj, pj] at hp
  exact hp

/-- **Changing a program changes a data slice by at most a complement.** Fix any output of a
Boolean circuit with binary XOR (inequality of bits) and nullary $0,1$ gates. Its input has a
block of $k$ program bits followed by $n$ data bits. For any two fixed program words $p,q$,
there is a bit $b$ such that, at every data word $x$, the output on $(p,x)$ is the output on
$(q,x)$ XOR $b$. The program words do not vary with $x$; neither needs to encode a valid program.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
Exercise 5.10, pp. 212–213, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
The slice identity strengthens the exercise's impossibility conclusion. -/
public theorem program_slices {k n m : ℕ} (c : Circuit XB (k + n) m) (o : Fin m)
    (p q : Fin k → Bool) : ∃ b : Bool, ∀ x : Fin n → Bool,
      c.eval xorWithConstants (Fin.append p x) o =
        (c.eval xorWithConstants (Fin.append q x) o ^^ b) := by
  let z : Fin n → Bool := fun _ => false
  refine ⟨c.eval xorWithConstants (Fin.append p z) o ^^ c.eval xorWithConstants (Fin.append q z) o,
    fun x => ?_⟩
  rw [← Bool.xor_assoc, ternary]
  congr 2
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]; cases p j <;> cases q j <;> rfl
  · simp [z]

-- Vary the two named pins, preserving every other coordinate of `base`.
private def face {n : ℕ} (base : Fin n → Bool) (i j : Fin n) (a b : Bool) (t : Fin n) : Bool :=
  if t = i then a else if t = j then b else base t

private theorem face_parity {k n m : ℕ} (c : Circuit XB (k + n) m) (o : Fin m) (p : Fin k → Bool)
    (base : Fin n → Bool) (i j : Fin n) :
    let f := fun a b => c.eval xorWithConstants (Fin.append p (face base i j a b)) o
    (f false false ^^ f false true ^^ f true false) = f true true := by
  dsimp only
  rw [ternary]
  congr 2
  funext t
  refine Fin.addCases (fun u => ?_) (fun u => ?_) t
  · simp only [Fin.append_left]; cases p u <;> rfl
  · by_cases hi : u = i <;> by_cases hj : u = j <;> simp [face, hi, hj]

private def corners (a b c d i j : Bool) : Bool := if i then (if j then d else c) else
  (if j then b else a)

private def badCount (f : Bool → Bool → Bool) : ℕ :=
  (Finset.univ.filter fun v : Bool × Bool => f v.1 v.2 ≠ !(v.1 && v.2)).card

private theorem count_corners : ∀ a b c d : Bool, (a ^^ b ^^ c) = d →
    badCount (corners a b c d) = 1 ∨ badCount (corners a b c d) = 3 := by decide

/-- **An odd number of errors on every NAND face.** Fix a circuit made from binary exclusive-or
and constant $0,1$ gates, one designated output, and a fixed $k$-bit program word. Of the $n$
Boolean data pins choose distinct indices $i,j$ and hold all other bits at any prescribed values.
Let $(a,b)$ run over the four possible settings of $(i,j)$. Compared with NAND, which is false
only at $(1,1)$, the output is wrong on exactly one or exactly three settings. In particular,
its error probability is at least $1/4$ for a uniformly chosen pair, for every fixed program.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
Exercise 5.10, pp. 212–213, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
The count is a quantitative consequence for a program slice testing two independent data pins. -/
public theorem nand_face_errors {k n m : ℕ} (c : Circuit XB (k + n) m) (o : Fin m)
    (p : Fin k → Bool) (base : Fin n → Bool) (i j : Fin n) (hij : i ≠ j) :
    let data := fun v : Bool × Bool => Function.update (Function.update base i v.1) j v.2
    let errors := Finset.univ.filter fun v : Bool × Bool =>
      c.eval xorWithConstants (Fin.append p (data v)) o ≠ !((data v i) && (data v j))
    errors.card = 1 ∨ errors.card = 3 := by
  let f := fun a b => c.eval xorWithConstants (Fin.append p (face base i j a b)) o
  have h := count_corners _ _ _ _ (face_parity c o p base i j)
  have hf : corners (f false false) (f false true) (f true false) (f true true) = f := by
    funext a b; cases a <;> cases b <;> rfl
  change badCount (corners (f false false) (f false true) (f true false) (f true true)) = 1 ∨
    badCount (corners (f false false) (f false true) (f true false) (f true true)) = 3 at h
  rw [hf] at h
  have huv (v : Bool × Bool) : Function.update (Function.update base i v.1) j v.2 =
      face base i j v.1 v.2 := by
    funext t; by_cases hi : t = i <;> by_cases hj : t = j <;> simp_all [face, Function.update]
  have left (a b) : face base i j a b i = a := by simp [face]
  have right (a b) : face base i j a b j = b := by simp [face, hij.symm]
  simpa only [huv, left, right, badCount, f] using h

/-- **A quarter-error bound over all data words.** Give a Boolean circuit with XOR and nullary
$0,1$ gates a fixed $k$-bit program followed by $2+t$ data bits. Compare any designated output
with NAND of the first two data bits, i.e. the negation of their conjunction. At least $2^t$
of the $2^{2+t}$ data words are errors. Thus even after fixing the program, uniformly random
data cannot give success probability greater than $3/4$.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
Exercise 5.10, pp. 212–213, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
The numerical error bound is derived here, not asserted in the exercise. -/
public theorem nand_slice_error_count {k t m : ℕ} (c : Circuit XB (k + (2 + t)) m)
    (o : Fin m) (p : Fin k → Bool) :
    2 ^ t ≤ (Finset.univ.filter fun x : Fin (2 + t) → Bool =>
      c.eval xorWithConstants (Fin.append p x) o ≠
        !(x ((0 : Fin 2).castAdd t) && x ((1 : Fin 2).castAdd t))).card := by
  classical
  let i := (0 : Fin 2).castAdd t
  let j := (1 : Fin 2).castAdd t
  let base (z : Fin t → Bool) := Fin.append (fun _ : Fin 2 => false) z
  let data (z : Fin t → Bool) (v : Bool × Bool) :=
    Function.update (Function.update (base z) i v.1) j v.2
  let bad := fun x : Fin (2 + t) → Bool =>
    c.eval xorWithConstants (Fin.append p x) o ≠ !(x i && x j)
  have pick (z : Fin t → Bool) : ∃ v, bad (data z v) := by
    let E := Finset.univ.filter fun v => bad (data z v)
    have h : E.card = 1 ∨ E.card = 3 := nand_face_errors c o p (base z) i j (by
      intro e; have := congrArg Fin.val e; contradiction)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
    exact ⟨v, (Finset.mem_filter.mp hv).2⟩
  choose w hw using pick
  have tail (z : Fin t → Bool) (v : Bool × Bool) (a : Fin t) : data z v (Fin.natAdd 2 a) = z a := by
    have sep (u : Fin 2) : Fin.natAdd 2 a ≠ u.castAdd t := by
      intro h; have hv := congrArg Fin.val h; change 2 + a.val = u.val at hv; omega
    simp only [data, j, i, Function.update_of_ne (sep _), base, Fin.append_right]
  have card := Finset.card_le_card_of_injOn (s := Finset.univ) (t := Finset.univ.filter bad)
    (fun z => data z (w z)) (fun z _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw z⟩) (by
      intro z _ z' _ e; funext a; simpa only [tail] using congrFun e (Fin.natAdd 2 a))
  change 2 ^ t ≤ (Finset.univ.filter bad).card
  simpa using card

private def nandPins {n : ℕ} (i j : Fin n) : Circuit NB n 1 :=
  ⟨.gate .empty ⟨(), ![.input i, .input j]⟩, fun _ => .gate 0⟩

/-- **No split-code XOR evaluator for bounded NAND programs.** Let $n≥2$ be the number of Boolean
data pins and let the permitted number $s$ of two-input NAND gates be at least one. Assign any
$k$-bit description to each one-output NAND circuit with at most $s$ gates, independently of
its data. For every proposed one-output evaluator over binary XOR and the two Boolean constants,
there is a permitted program and a data word on which evaluation of the concatenated description
and data gives the wrong bit. In fact a single NAND gate suffices; unused data pins are allowed.
No behavior is required on words outside the encoder's image.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
Exercise 5.10, pp. 212–213, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
The program-length and padding conventions here are parametric: this applies in particular
when the total number $k+n$ of Boolean pins is $n^2$ and the budget admits one gate. -/
public theorem bounded_nand_obstruction {k n s : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ s)
    (encode : (P : Circuit NB n 1) → P.size ≤ s → Fin k → Bool) (c : Circuit XB (k + n) 1) :
    ∃ (P : Circuit NB n 1) (h : P.size ≤ s), P.size = 1 ∧ ∃ x : Fin n → Bool,
      c.eval xorWithConstants (Fin.append (encode P h) x) 0 ≠ P.eval NAND x 0 := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let P := nandPins i j
  have hP : P.size ≤ s := hs
  refine ⟨P, hP, rfl, ?_⟩
  let base : Fin n → Bool := fun _ => false
  let data := fun v : Bool × Bool => Function.update (Function.update base i v.1) j v.2
  let E := Finset.univ.filter fun v : Bool × Bool =>
    c.eval xorWithConstants (Fin.append (encode P hP) (data v)) 0 ≠ !((data v i) && (data v j))
  have he : E.card = 1 ∨ E.card = 3 :=
    nand_face_errors c 0 (encode P hP) base i j (by
      intro e; have := congrArg Fin.val e; contradiction)
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
  exact ⟨data v, (Finset.mem_filter.mp hv).2⟩

-- A syntactic variant for conventions that count an input only when it occurs in a line.
private def mentions {n : ℕ} : (t : ℕ) → (Fin t → Fin n) → Program NB n t
  | 0, _ => .empty
  | t+1, a => (mentions t (a ∘ Fin.castSucc)).gate ⟨(), fun _ => .input (a (Fin.last t))⟩

private def operand {n g : ℕ} (l : Line NB n g) (e : Fin 2) := l.wires e

private theorem mentions_wire {n : ℕ} (t : ℕ) (a : Fin t → Fin n) (j : Fin t) :
    operand ((mentions t a).lines j) 0 = .input (a j) := by
  induction t with
  | zero => exact j.elim0
  | succ t ih =>
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [mentions, Program.lines_gate_last]; rfl
    · rw [mentions, Program.lines_gate_castSucc]
      change (operand ((mentions t (a ∘ Fin.castSucc)).lines i) 0).castSucc = _
      rw [ih]; rfl

/-- **The obstruction persists when every data pin must be read.** Take $n=2+t$ Boolean inputs
and allow $s≥t+1$ binary NAND gates per one-output program. Assign each permitted circuit a
fixed $k$-bit code independent of the data. For any one-output Boolean evaluator using only
binary exclusive-or and constant $0,1$ gates, there is a permitted program in which each input
occurs as a gate operand. With that program's code fixed before the raw data bits, the evaluator
errs on at least $2^t$ data words. The witness uses $t$ irrelevant gates to read the extra pins,
then designates its last gate, the NAND of the first two inputs.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
Exercise 5.10, pp. 212–213, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
The witness fits the exercise's $n^{1.1}$ line allowance; the argument uses only valid pairs
and also works with split descriptions padded to $k+n=n^2$ bits. -/
public theorem all_pins_nand_obstruction {k t s : ℕ} (hs : t + 1 ≤ s)
    (encode : (P : Circuit NB (2 + t) 1) → P.size ≤ s → Fin k → Bool)
    (c : Circuit XB (k + (2 + t)) 1) :
    ∃ (P : Circuit NB (2 + t) 1) (h : P.size ≤ s),
      (∀ i, ∃ j e, (P.program.lines j).wires e = Wire.input i) ∧
      2 ^ t ≤ (Finset.univ.filter fun x : Fin (2 + t) → Bool =>
        c.eval xorWithConstants (Fin.append (encode P h) x) 0 ≠ P.eval NAND x 0).card := by
  let q := mentions t (Fin.natAdd 2)
  let last : Line NB (2 + t) t := ⟨(), fun e => .input (Fin.castAdd t e)⟩
  let P : Circuit NB (2 + t) 1 := ⟨q.gate last, fun _ => .gate (Fin.last t)⟩
  have hP : P.size ≤ s := hs
  refine ⟨P, hP, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun e => ?_) (fun j => ?_) i
    · refine ⟨Fin.last t, e, ?_⟩
      change operand ((q.gate last).lines (Fin.last t)) e = _
      rw [Program.lines_gate_last]; rfl
    · refine ⟨j.castSucc, 0, ?_⟩
      change operand ((q.gate last).lines j.castSucc) 0 = _
      rw [Program.lines_gate_castSucc]
      change (operand ((mentions t (Fin.natAdd 2)).lines j) 0).castSucc = _
      rw [mentions_wire]; rfl
  · have val (x : Fin (2 + t) → Bool) :
        P.eval NAND x 0 = !(x ((0 : Fin 2).castAdd t) && x ((1 : Fin 2).castAdd t)) := by
      change (q.gate last).eval NAND x (Fin.last t) = _
      rw [Program.eval_gate_last]; rfl
    simpa only [val] using nand_slice_error_count c 0 (encode P hP)

end Cslib.Circuits.XorEvaluator
