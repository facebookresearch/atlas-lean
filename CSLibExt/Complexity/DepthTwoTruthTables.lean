/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.OfFn
public import MathlibExt.Probability.Distributions.XorConstruction
import Mathlib.Tactic

/-!
# Depth-two synthesis and parity's monochromatic cubes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.3, Definition 7.26 and Lemma 7.28, pp. 236–237. Vadhan gives a depth-two truth-table upper
bound in the unbounded fan-in model. The particular synthesis, signed-input convention,
shared-negation cost and exact parity lower bound for these row networks are proved here.
-/

@[expose] public section
open Finset

namespace DepthTwoTruthTables

variable {n : ℕ}
local notation "Word" n => Fin n → Bool
local notation "Row" n => List (Fin n × Bool)

/-- **Two-level unbounded-fan-in net.** The rows are ordered lists of literal connections,
including repeated or conflicting connections. A DNF (`side=true`) ORs conjunctions; a CNF
(`side=false`) ANDs disjunctions. A row stores the coordinate values on which it forces `side`.
Thus the same signed cube is used as a term in DNF and as a falsifying pattern in CNF.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.3, Definition 7.26, p. 236, uses unbounded AND/OR and input literals. This explicit
alternating normal-form representation is used here. -/
structure Form (n : ℕ) where
  side : Bool
  rows : List (Row n)
  deriving DecidableEq

/-- **Evaluating the literal wires and both gate layers.** For an `n`-bit input, a connection
uses the positive input when its stored value equals the form's side and its complement
otherwise. Empty AND is true and empty OR is false, including at the output gate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.3, Definition 7.26 and Lemma 7.28, pp. 236–237. The source permits constant inputs; the
nullary gate convention here realizes the constant cases. -/
def Form.eval (C : Form n) (x : Word n) : Bool :=
  let lit (p : Fin n × Bool) := if p.2 = C.side then x p.1 else !x p.1
  if C.side then C.rows.any (fun r => r.all lit) else C.rows.all (fun r => r.any lit)

/-- **Literal inputs requiring an inverter.** If negated inputs are not free, prepare one
shared NOT per distinct index that has a negative connection anywhere in the two-level net.
This is a set of coordinates, not a count of negative literal occurrences.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.3, Definition 7.26, p. 236, treats negations as input gates. The additional charged-inverter
convention is separate from the book's size convention. -/
def Form.inverters (C : Form n) : Finset (Fin n) :=
  univ.filter fun i => C.rows.any fun r => r.any fun p => decide (p.1 = i ∧ p.2 ≠ C.side)

/-- **Shared inverter bank.** Given the input bits of a two-level net, produce one inverted
bit per negatively used input index in increasing order. Every row drawing on one index can
reference the same entry even if the literal occurs multiple times.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.3, Definition 7.26, p. 236, gives negated literals for free. This materialized bank
specifies the separate convention charging each shared NOT once. -/
def Form.bank (C : Form n) (x : Word n) : Vector Bool C.inverters.card :=
  .ofFn fun k => !x ((C.inverters.orderIsoOfFin rfl) k)

/-- **All occurrences read the shared bank.** If a literal connection in any row needs a
negative input, its coordinate is in the inverter set. Its unique address in the ordered bank
is independent of row and position, and its value equals the needed complement.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.3, p. 236, uses signed inputs. Correctness of the shared charged bank below concerns the
implementation here. -/
theorem bank_read (C : Form n) (x : Word n) (r : Row n) (hr : r ∈ C.rows) (p : Fin n × Bool)
    (hp : p ∈ r) (hn : p.2 ≠ C.side) : ∃ h : p.1 ∈ C.inverters,
      (C.bank x)[((C.inverters.orderIsoOfFin rfl).symm ⟨p.1, h⟩).val] = !x p.1 := by
  have h : p.1 ∈ C.inverters := by
    simp only [Form.inverters, mem_filter, mem_univ, true_and, List.any_eq_true, decide_eq_true_eq]
    exact ⟨r, hr, p, hp, rfl, hn⟩
  exact ⟨h, by simp only [Form.bank, Vector.getElem_ofFn, Fin.eta, OrderIso.apply_symm_apply]⟩

/-- **Syntactic size metrics.** For a two-level form return, respectively, the count of AND/OR
gates, the count of literal-to-row wires (with multiplicity), and the gate count when shared
input NOTs are charged. There is one output gate, one per row, and no NOT between the two layers.
The structural depth is at most two with literal inputs, or three if input inverters are gates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.3, Definition 7.26 and Lemma 7.28, pp. 236–237, count computation gates, not literal
occurrences. The latter two metrics are included here for comparison. -/
def Form.resources (C : Form n) : ℕ × ℕ × ℕ :=
  (C.rows.length + 1, (C.rows.map List.length).sum, C.rows.length + 1 + C.inverters.card)

/-- **Subcube-cover semantics.** For a DNF or CNF in row form and an input `x`, the output
equals its chosen side exactly if at least one row has all its coordinate requirements met.
A contradictory row therefore covers nothing, whereas repeating a literal preserves the cube.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.3, Lemma 7.28, p. 237, gives the depth-two upper bound. This coverage criterion for the
explicit row syntax is proved here. -/
theorem eval_side (C : Form n) (x : Word n) : C.eval x = C.side ↔
    ∃ r ∈ C.rows, ∀ p ∈ r, x p.1 = p.2 := by
  have h (s : Bool) (p : Fin n × Bool) : (if p.2 = s then x p.1 else !x p.1) = s ↔
      x p.1 = p.2 := by cases s <;> cases hp : p.2 <;> cases hx : x p.1 <;> simp_all
  cases C with
  | mk s rs =>
    cases s <;> simp [Form.eval, List.all_eq_false, h]

private def indexEquiv (n : ℕ) : (Word n) ≃ Fin (2 ^ n) :=
  ((Equiv.refl (Fin n)).arrowCongr finTwoEquiv.symm).trans finFunctionFinEquiv

/-- **Indexed truth class.** Enumerate all binary assignments by their binary integer codes and
keep precisely the addresses where `f` takes the selected Boolean value `b`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.3, Lemma 7.28, p. 237, gives truth-table synthesis. This integer address enumeration and the
choice between truth classes are specified here. -/
def indices (f : (Word n) → Bool) (b : Bool) : Finset (Fin (2 ^ n)) :=
  univ.filter fun i => f (fun j => finTwoEquiv (finFunctionFinEquiv.symm i j)) = b

/-- **Synthesis from the smaller truth class.** Pick the smaller of the numbers of true and
false assignments (DNF on ties). For each selected integer address use one full row, in
coordinate order. No gates or wires are allocated for rows on the other side.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.3, Lemma 7.28, p. 237, states existence with size `2^n`. The minority-side algorithm and the
ensuing exact resource formulas are established here. -/
def synthesize (f : (Word n) → Bool) : Form n :=
  let b := decide ((indices f true).card ≤ (indices f false).card)
  ⟨b, ((indices f b).sort (· ≤ ·)).map fun i => List.ofFn fun j : Fin n =>
    (j, finTwoEquiv (finFunctionFinEquiv.symm i j))⟩

private theorem decode_eq (i : Fin (2 ^ n)) (j : Fin n) :
    (indexEquiv n).symm i j = finTwoEquiv (finFunctionFinEquiv.symm i j) := rfl

private theorem models_full (x : Word n) (i : Fin (2 ^ n)) :
    (∀ p ∈ List.ofFn (fun j : Fin n => (j, finTwoEquiv (finFunctionFinEquiv.symm i j))),
      x p.1 = p.2) ↔ x = (indexEquiv n).symm i := by
  simp only [List.forall_mem_ofFn_iff]
  exact funext_iff.symm

/-- **Correctness and resources of synthesis.** Let `M` be the smaller truth-class cardinality
of a Boolean truth table on `n` coordinates. Its synthesized form computes it everywhere. The
form has exactly `M+1` computation gates and `nM` literal occurrences. Counting a shared NOT
per needed input adds at most `n` gates. In particular `M+1≤2^n`, also at `n=0`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.3, Lemma 7.28, p. 237, states the `2^n` size bound. Here the smaller-side counts and
shared-inverter overhead are proved separately. -/
theorem synthesis_spec (f : (Word n) → Bool) :
    let C := synthesize f
    let M := min (indices f true).card (indices f false).card
    (∀ x, C.eval x = f x) ∧ C.resources.1 = M + 1 ∧ C.resources.2.1 = M * n ∧
      C.resources.2.2 ≤ M + 1 + n ∧ M + 1 ≤ 2 ^ n := by
  let C := synthesize f
  let b := C.side
  have hc : (indices f b).card = min (indices f true).card (indices f false).card := by
    dsimp [b, C, synthesize]
    by_cases h : (indices f true).card ≤ (indices f false).card
    · simp [h]
    · simp [h, min_eq_right (le_of_not_ge h)]
  have hrs : C.rows.length = (indices f b).card := by simp [C, b, synthesize]
  have hw : (C.rows.map List.length).sum = C.rows.length * n := by
    simp [C, synthesize, Function.comp_def, List.map_const']
  have hsum : (indices f true).card + (indices f false).card = 2 ^ n := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 ^ n))))
      (fun i => f (fun j => finTwoEquiv (finFunctionFinEquiv.symm i j)) = true)
    simpa only [indices, Bool.not_eq_true, card_univ, Fintype.card_fin] using h
  let M := min (indices f true).card (indices f false).card
  have hi : C.inverters.card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
  change (∀ x, C.eval x = f x) ∧ _
  refine ⟨?_, congrArg (· + 1) (hrs.trans hc), ?_, ?_, ?_⟩
  · intro x
    have h : C.eval x = b ↔ f x = b := calc
      C.eval x = b ↔ ∃ r ∈ C.rows, ∀ p ∈ r, x p.1 = p.2 := eval_side C x
      _ ↔ ∃ i ∈ indices f b, x = (indexEquiv n).symm i := by
        constructor
        · rintro ⟨r, hr, hx⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
          exact ⟨i, (mem_sort _).1 hi, (models_full x i).1 hx⟩
        · rintro ⟨i, hi, hx⟩
          exact ⟨_, List.mem_map_of_mem ((mem_sort _).2 hi), (models_full x i).2 hx⟩
      _ ↔ f x = b := by
        change (∃ i ∈ univ.filter (fun i => f ((indexEquiv n).symm i) = b), _) ↔ _
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨i, hfi, rfl⟩; exact hfi
        · intro hx; exact ⟨indexEquiv n x, by simpa using hx, by simp⟩
    exact (by decide : ∀ a c t : Bool, (a = t ↔ c = t) → a = c) _ _ _ h
  · change (C.rows.map List.length).sum = M * n
    rw [hw, hrs, hc]
  · change C.rows.length + 1 + C.inverters.card ≤ M + 1 + n
    rw [hrs, hc]; exact Nat.add_le_add_left hi _
  · have pos := Nat.two_pow_pos n
    omega

/-- **Parity.** The XOR of all bits of an `n`-bit Boolean tuple, with the empty tuple having
parity false: `MathlibExt.Probability.XorConstruction.parity` with `n` made explicit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.3, Theorem 7.27, p. 237, concerns parity against constant depth. Here parity is used only
for an exact normal-form lower bound, not average-case hardness. -/
abbrev parity (n : ℕ) (x : Word n) : Bool := MathlibExt.Probability.XorConstruction.parity x

/-- **Parity by its first bit.** On `n+1` bits, parity is the XOR of the first bit with the
parity of the remaining `n` bits. -/
private theorem parity_succ (n : ℕ) (x : Fin (n + 1) → Bool) :
    parity (n + 1) x = xor (x 0) (parity n (fun i => x i.succ)) := by
  induction n with
  | zero => simp [parity, MathlibExt.Probability.XorConstruction.parity]
  | succ n ih =>
    simp only [parity] at ih ⊢
    rw [MathlibExt.Probability.XorConstruction.parity.eq_2, ih (Fin.init x),
      MathlibExt.Probability.XorConstruction.parity.eq_2 (n := n)
        (fun i : Fin (n + 1) => x i.succ)]
    have e : Fin.init (fun i : Fin (n + 1) => x i.succ) = fun i => Fin.init x i.succ := rfl
    rw [e]
    simp only [Fin.init, Fin.succ_last, Fin.castSucc_zero]
    cases x 0 <;> simp

private theorem flip_parity (i : Fin n) (x : Word n) :
    parity n (Function.update x i (!x i)) = !(parity n x) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [parity_succ, Function.update, Fin.succ_ne_zero]
    | succ j =>
      have e : (fun t : Fin n => Function.update x j.succ (!x j.succ) t.succ) =
          Function.update (fun t => x t.succ) j (!x j.succ) := by
        funext t; by_cases ht : t = j <;> simp [Function.update, ht]
      simp only [parity_succ, Function.update_of_ne (Fin.succ_ne_zero _).symm, e, ih]
      cases x 0 <;> simp

private def extend (b : Bool) (x : Word n) : Word (n + 1) := Fin.cons (xor b (parity n x)) x

private theorem ext_parity (b : Bool) (x : Word n) : parity (n + 1) (extend b x) = b := by
  simp only [parity_succ, extend, Fin.cons_zero, Fin.cons_succ]
  cases b <;> cases parity n x <;> rfl

private theorem extend_inj (b : Bool) : Function.Injective (extend (n := n) b) := by
  intro x y h
  exact funext fun i => by simpa [extend] using congrFun h i.succ

/-- **Every satisfiable parity row fixes every bit.** Let `C` be a DNF or CNF that computes
parity on every input. If a row covers `x` (all its stored literals match), every coordinate
occurs in that row. Otherwise flipping a missing coordinate would still be covered and would
reverse parity. In particular dead or contradictory rows cannot be used as witnesses here.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.3, p. 237, gives a general constant-depth parity result. This exact restriction on rows of a
two-level normal form is shown here. -/
theorem fixes_all (C : Form n) (hC : ∀ x, C.eval x = parity n x) (r : Row n) (hr : r ∈ C.rows)
    (x : Word n) (hx : ∀ p ∈ r, x p.1 = p.2) (i : Fin n) : i ∈ r.map Prod.fst := by
  by_contra hi
  let y := Function.update x i (!x i)
  have hy (p) (hp : p ∈ r) : y p.1 = p.2 := by
    have e : p.1 ≠ i := by rintro rfl; exact hi (List.mem_map_of_mem hp)
    simpa [y, Function.update_of_ne e] using hx p hp
  have h₁ := (hC x).symm.trans ((eval_side C x).2 ⟨r, hr, hx⟩)
  have h₂ := (hC y).symm.trans ((eval_side C y).2 ⟨r, hr, hy⟩)
  rw [flip_parity] at h₂
  cases parity n x <;> simp_all

/-- **Parity lower bound in both orientations.** On `n+1` inputs, every DNF computing parity
needs at least $2^n$ terms, and every CNF computing it needs at least $2^n$ clauses. In either
case the total number of literal occurrences is at least $(n+1)2^n$. The inequalities count
rows and connections in the given syntax, even when it includes duplicates or dead rows.
The output gate is additional. They are worst-case exact-representation bounds, not a claim
about approximating parity by deeper or more general circuits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.3, Theorem 7.27 and Lemma 7.28, p. 237, discuss general parity hardness and depth-two
synthesis. This exact lower bound is proved by counting covered inputs. -/
theorem parity_lower (C : Form (n + 1)) (hC : ∀ x, C.eval x = parity (n + 1) x) :
    2 ^ n ≤ C.rows.length ∧ 2 ^ n * (n + 1) ≤ C.resources.2.1 := by
  classical
  let w (u : Word n) := extend C.side u
  have witness (u : Word n) : ∃ j : Fin C.rows.length, ∀ p ∈ C.rows.get j, w u p.1 = p.2 := by
    obtain ⟨r, hr, hx⟩ := (eval_side C (w u)).1 ((hC _).trans (ext_parity _ _))
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨j, hx⟩
  choose j hj using witness
  have allCoords (u : Word n) := fixes_all C hC _ (C.rows.get_mem (j u)) _ (hj u)
  have inj : Function.Injective j := by
    intro u v he
    apply extend_inj C.side
    funext i
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (allCoords u i)
    exact (hj u p hp).trans (hj v p (he ▸ hp)).symm
  have hlen (u : Word n) : n + 1 ≤ (C.rows.get (j u)).length := by
    let coords := (C.rows.get (j u)).map Prod.fst
    have full : coords.toFinset = univ :=
      eq_univ_of_forall fun i => List.mem_toFinset.mpr (allCoords u i)
    have h := coords.toFinset_card_le
    rw [full, card_univ, Fintype.card_fin] at h
    simpa [coords] using h
  refine ⟨by simpa using Fintype.card_le_of_injective j inj, ?_⟩
  calc
    2 ^ n * (n + 1) = ∑ _ : Word n, (n + 1) := by simp
    _ ≤ ∑ u : Word n, (C.rows.get (j u)).length := sum_le_sum fun u _ => hlen u
    _ = ∑ i ∈ univ.image j, (C.rows.get i).length :=
      (sum_image (f := fun i => (C.rows.get i).length) inj.injOn).symm
    _ ≤ ∑ i, (C.rows.get i).length := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = C.resources.2.1 := Fin.sum_univ_fun_getElem C.rows List.length

/-- **Exact parity resources attained by synthesis.** For parity on `n+1` bits, the minority
construction uses precisely $2^n+1$ AND/OR gates and $(n+1)2^n$ literal connections.
Together with the lower bound this gives both minima in the two-layer row representation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.3, Lemma 7.28, p. 237, gives an upper bound for every Boolean function. The equality and
matching lower bound here concern exact parity in normal form. -/
theorem parity_exact (n : ℕ) :
    let C := synthesize (parity (n + 1))
    C.resources.1 = 2 ^ n + 1 ∧ C.resources.2.1 = 2 ^ n * (n + 1) := by
  let f := parity (n + 1)
  obtain ⟨he, hg, hw, _, _⟩ := synthesis_spec f
  have hlo := (parity_lower _ he).1
  have ht := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 ^ (n + 1)))))
    (fun i => f (fun j => finTwoEquiv (finFunctionFinEquiv.symm i j)) = true)
  have total : (indices f true).card + (indices f false).card = 2 ^ n * 2 := by
    simpa only [indices, Bool.not_eq_true, card_univ, Fintype.card_fin, pow_succ] using ht
  change (synthesize f).rows.length + 1 = _ at hg
  have hm : min (indices f true).card (indices f false).card = 2 ^ n := by omega
  exact ⟨hg.trans (by rw [hm]), hw.trans (by rw [hm])⟩

end DepthTwoTruthTables
