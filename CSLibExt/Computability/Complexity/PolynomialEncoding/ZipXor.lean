/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.BitOps
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Tactic.FinCases

/-!
# Polynomial-time bitwise exclusive or

Bitwise exclusive or of two bit strings, `List.zipWith xor`, which is as long as the shorter
string, is computable in polynomial time for the canonical bitstring encodings
(`isPolyTime_zipWith_xor`). So is, for each `n`, the exclusive or of a bit string `c` with `n`
zeros followed by a bit string `d` (`isPolyTime_zipWith_xor_replicate`), which keeps the first `n`
bits of `c` and XORs `d` into the rest.

The work is done by a component machine with four stacks, run by the reduction host
(`Cslib.Complexity.Host.isPolyTime_reduction`) on the raw bit string `delimit c ++ d`: it moves
the payload `c` of the self-delimited block to a scratch stack, pushes `n` zeros onto the rest
`d`, moves `c` back into its order onto a third stack, pops the third stack and the input stack
together while both are nonempty, pushing the exclusive or of the two bits, and moves the result to
the output stack. On an input `x` it reaches its exit label within `4 |x| + 5` steps.
Finite-state scans of `CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan` turn the
canonical encoding of a pair `(c, d)` into `delimit c ++ d` and write the canonical encoding of the
result.
-/

public section

namespace Cslib.Complexity.PolynomialEncoding.ZipXor

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program Function
open _root_.Turing Cslib.Complexity Cslib.Complexity.PolynomialEncoding.StreamScan

-- The payload of the first self-delimited block of a raw bit string, and the rest after it.
private def splitDelim : List Bool → List Bool × List Bool
  | true :: b :: r => (b :: (splitDelim r).1, (splitDelim r).2)
  | false :: r => ([], r)
  | _ => ([], [])

private theorem splitDelim_delimit_append (c d : List Bool) :
    splitDelim (delimit c ++ d) = (c, d) := by
  induction c with
  | nil => rfl
  | cons b c ih => simp [delimit, splitDelim, ih]

private theorem length_splitDelim_fst_le : ∀ x : List Bool, (splitDelim x).1.length ≤ x.length
  | true :: b :: r => by
    have := length_splitDelim_fst_le r
    simp [splitDelim]
    omega
  | false :: r => by simp [splitDelim]
  | [true] => by simp [splitDelim]
  | [] => by simp [splitDelim]

-- What the component machine computes from the raw bit string `delimit c ++ d`.
private def zipXorRaw (n : ℕ) (x : List Bool) : List Bool :=
  List.zipWith xor (splitDelim x).1 (List.replicate n false ++ (splitDelim x).2)

-- Labels of the component machine.
private inductive ZipLabel | tag | bit | pad | turn | zip | out | done
  deriving DecidableEq

private instance : Fintype ZipLabel where
  elems := ⟨↑[ZipLabel.tag, .bit, .pad, .turn, .zip, .out, .done], by decide⟩
  complete := fun x => by cases x <;> decide

-- The component machine: stack 0 holds the input, stack 1 is scratch, stack 2 holds the first
-- block in order, stack 3 receives the output.
private def zipProg (n : ℕ) : ZipLabel → TM2.Stmt (fun _ : Fin 4 => Bool) ZipLabel Bool
  | .tag => .peek 0 (fun _ o => o.isNone) <| .branch id (.goto fun _ => .pad)
      (.pop 0 (fun _ o => o.getD false) <|
        .branch id (.goto fun _ => .bit) (.goto fun _ => .pad))
  | .bit => .peek 0 (fun _ o => o.isNone) <| .branch id (.goto fun _ => .pad)
      (.pop 0 (fun _ o => o.getD false) <| .push 1 id <| .goto fun _ => .tag)
  | .pad => emit 0 (List.replicate n false) .turn
  | .turn => moveB 1 2 some id .turn .zip
  | .zip => .peek 2 (fun _ o => o.isNone) <| .branch id (.goto fun _ => .out)
      (.peek 0 (fun _ o => o.isNone) <| .branch id (.goto fun _ => .out)
        (.pop 2 (fun _ o => o.getD false) <| .pop 0 (fun s o => s ^^ o.getD false) <|
          .push 1 id <| .goto fun _ => .zip))
  | .out => moveB 1 3 some id .out .done
  | .done => .halt

-- Stack contents of the component machine.
private def zst (s0 s1 s2 s3 : List Bool) : Fin 4 → List Bool
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | 3 => s3

private theorem zst_update0 (s0 s1 s2 s3 l : List Bool) :
    update (zst s0 s1 s2 s3) 0 l = zst l s1 s2 s3 := by
  funext k
  fin_cases k <;> rfl

private theorem zst_update1 (s0 s1 s2 s3 l : List Bool) :
    update (zst s0 s1 s2 s3) 1 l = zst s0 l s2 s3 := by
  funext k
  fin_cases k <;> rfl

private theorem zst_update2 (s0 s1 s2 s3 l : List Bool) :
    update (zst s0 s1 s2 s3) 2 l = zst s0 s1 l s3 := by
  funext k
  fin_cases k <;> rfl

private theorem read_run (n : ℕ) (s2 s3 : List Bool) : ∀ (x acc : List Bool) (v : Bool), ∃ v',
    RunLe (zipProg n) (x.length + 1) ⟨some .tag, v, zst x acc s2 s3⟩
      ⟨some .pad, v', zst (splitDelim x).2 ((splitDelim x).1.reverse ++ acc) s2 s3⟩
  | [], acc, v => ⟨true, Run.le (Run.single (by simp [zipProg, zst, splitDelim])) (by simp)⟩
  | false :: r, acc, v => ⟨false, Run.le (Run.single (by
      simp [zipProg, zst, splitDelim, zst_update0])) (by simp)⟩
  | [true], acc, v => by
    refine ⟨true, Run.le (Run.head (d := ⟨some ZipLabel.bit, true, zst [] acc s2 s3⟩) ?_
      (Run.single ?_)) (by simp)⟩
    · simp [TM2.step, zipProg, zst, zst_update0]
    · simp [zipProg, zst, splitDelim]
  | true :: b :: r, acc, v => by
    obtain ⟨v', h⟩ := read_run n s2 s3 r (b :: acc) b
    refine ⟨v', ?_⟩
    have h₁ : Run (zipProg n) 2 ⟨some .tag, v, zst (true :: b :: r) acc s2 s3⟩
        ⟨some .tag, b, zst r (b :: acc) s2 s3⟩ := by
      refine Run.head (d := ⟨some ZipLabel.bit, true, zst (b :: r) acc s2 s3⟩) ?_ (Run.single ?_)
      · simp [TM2.step, zipProg, zst, zst_update0]
      · simp [zipProg, zst, zst_update0, zst_update1]
    have h₂ : RunLe (zipProg n) ((true :: b :: r).length + 1)
        ⟨some .tag, v, zst (true :: b :: r) acc s2 s3⟩
        ⟨some .pad, v', zst (splitDelim r).2 ((splitDelim r).1.reverse ++ b :: acc) s2 s3⟩ :=
      ((h₁.le le_rfl).trans h).mono (by simp; omega)
    simpa [splitDelim, List.reverse_cons, List.append_assoc] using h₂

private theorem zip_run (n : ℕ) (s3 : List Bool) :
    ∀ (a d acc : List Bool) (v : Bool), ∃ v' s0 s2,
    RunLe (zipProg n) (a.length + 1) ⟨some .zip, v, zst d acc a s3⟩
      ⟨some .out, v', zst s0 ((List.zipWith xor a d).reverse ++ acc) s2 s3⟩
  | [], d, acc, v => ⟨true, d, [], Run.le (Run.single (by simp [zipProg, zst])) (by simp)⟩
  | x :: a, [], acc, v =>
    ⟨true, [], x :: a, Run.le (Run.single (by simp [zipProg, zst])) (by simp)⟩
  | x :: a, y :: d, acc, v => by
    obtain ⟨v', s0, s2, h⟩ := zip_run n s3 a d ((x ^^ y) :: acc) (x ^^ y)
    refine ⟨v', s0, s2, ?_⟩
    have h₁ : Run (zipProg n) 1 ⟨some .zip, v, zst (y :: d) acc (x :: a) s3⟩
        ⟨some .zip, x ^^ y, zst d ((x ^^ y) :: acc) a s3⟩ :=
      Run.single (by simp [zipProg, zst, zst_update0, zst_update1, zst_update2])
    have h₂ : RunLe (zipProg n) ((x :: a).length + 1)
        ⟨some .zip, v, zst (y :: d) acc (x :: a) s3⟩
        ⟨some .out, v', zst s0 ((List.zipWith xor a d).reverse ++ (x ^^ y) :: acc) s2 s3⟩ :=
      ((h₁.le le_rfl).trans h).mono (by simp; omega)
    simpa [List.reverse_cons, List.append_assoc] using h₂

private theorem turn_run (n : ℕ) (s0 c : List Bool) (v : Bool) : ∃ v',
    Run (zipProg n) (c.length + 1) ⟨some .turn, v, zst s0 c.reverse [] []⟩
      ⟨some .zip, v', zst s0 [] c []⟩ := by
  obtain ⟨v', S', h, h1, h2, hk⟩ := moveB_run (M := zipProg n) (self := ZipLabel.turn)
    (next := .zip) (a := (1 : Fin 4)) (b := 2) (d := some) (g := id) rfl (by decide) c.reverse
    c.reverse [] v (zst s0 c.reverse [] []) (by simp [zst]) rfl rfl
  refine ⟨v', ?_⟩
  have hS : S' = zst s0 [] c [] := by
    funext k
    fin_cases k
    · exact hk 0 (by decide) (by decide)
    · exact h1
    · simpa [zst] using h2
    · exact hk 3 (by decide) (by decide)
  simpa [hS] using h

private theorem out_run (n : ℕ) (s0 s2 r : List Bool) (v : Bool) : ∃ v' S',
    Run (zipProg n) (r.length + 1) ⟨some .out, v, zst s0 r.reverse s2 []⟩ ⟨some .done, v', S'⟩ ∧
      S' 3 = r := by
  obtain ⟨v', S', h, -, h3, -⟩ := moveB_run (M := zipProg n) (self := ZipLabel.out)
    (next := .done) (a := (1 : Fin 4)) (b := 3) (d := some) (g := id) rfl (by decide) r.reverse
    r.reverse [] v (zst s0 r.reverse s2 []) (by simp [zst]) rfl rfl
  exact ⟨v', S', by simpa using h, by simpa [zst] using h3⟩

private theorem zipProg_run (n : ℕ) (x : List Bool) : ∃ v S',
    RunLe (zipProg n) (4 * x.length + 5) ⟨some .tag, false, zst x [] [] []⟩
      ⟨some .done, v, S'⟩ ∧ S' 3 = zipXorRaw n x := by
  obtain ⟨v₁, h₁⟩ := read_run n [] [] x [] false
  have h₂ : Run (zipProg n) 1 ⟨some .pad, v₁, zst (splitDelim x).2 (splitDelim x).1.reverse [] []⟩
      ⟨some .turn, v₁, zst (List.replicate n false ++ (splitDelim x).2) (splitDelim x).1.reverse
        [] []⟩ := by
    have := emit_run (M := zipProg n) (self := ZipLabel.pad) (next := .turn) (k := (0 : Fin 4))
      (xs := List.replicate n false) rfl v₁ (zst (splitDelim x).2 (splitDelim x).1.reverse [] [])
    simpa [zst_update0, zst] using this
  obtain ⟨v₃, h₃⟩ := turn_run n (List.replicate n false ++ (splitDelim x).2) (splitDelim x).1 v₁
  obtain ⟨v₄, s0, s2, h₄⟩ := zip_run n [] (splitDelim x).1
    (List.replicate n false ++ (splitDelim x).2) [] v₃
  obtain ⟨v₅, S', h₅, h5⟩ := out_run n s0 s2
    (List.zipWith xor (splitDelim x).1 (List.replicate n false ++ (splitDelim x).2)) v₄
  refine ⟨v₅, S', ?_, h5⟩
  have hc := length_splitDelim_fst_le x
  have hr : (List.zipWith xor (splitDelim x).1
      (List.replicate n false ++ (splitDelim x).2)).length ≤ (splitDelim x).1.length := by simp
  simp only [List.append_nil] at h₁ h₄
  exact ((((h₁.trans (h₂.le le_rfl)).trans (h₃.le le_rfl)).trans h₄).trans (h₅.le le_rfl)).mono
    (by omega)

private def zipComp (n : ℕ) : Host.Comp where
  K := Fin 4
  Γ := fun _ => Bool
  L := ZipLabel
  prog := zipProg n
  ks := [0, 1, 2, 3]
  ks_nodup := by decide
  mem_ks := by decide

private theorem isPolyTime_zipXorRaw (n : ℕ) : IsPolyTime (zipXorRaw n) := by
  refine Host.isPolyTime_reduction (c := zipComp n) (cX := (0 : Fin 4)) (cO := (3 : Fin 4))
    (gX := id) (start := ZipLabel.tag) (done := ZipLabel.done) (Equiv.refl Bool) (zipXorRaw n)
    (Polynomial.C 4 * Polynomial.X + Polynomial.C 5) rfl ?_
  intro x
  obtain ⟨v, S', h, hS⟩ := zipProg_run n x
  refine ⟨v, S', ?_, hS.trans (List.map_id _).symm⟩
  have hi : update (fun _ : Fin 4 => ([] : List Bool)) 0 (x.map id) = zst x [] [] [] := by
    funext k
    fin_cases k <;> simp [zst]
  change RunLe (zipProg n) ((Polynomial.C 4 * Polynomial.X + Polynomial.C 5).eval x.length)
    ⟨some .tag, false, update (fun _ : Fin 4 => ([] : List Bool)) 0 (x.map id)⟩
    ⟨some .done, v, S'⟩
  rw [hi]
  exact h.mono (by simp)

-- Reading back the canonical encoding of a bit list (as the private `unframeBits` of `StreamScan`).
private def unframe : List Bool → List Bool := blocks [] (fun b => [b]) (fun _ => [])

private theorem unframe_bitEncode (x : List Bool) : unframe (bitEncode x) = x := by
  rw [DenseSAT.Converter.bitEncode_list]
  induction x with
  | nil => simp [unframe, DenseSAT.Converter.encSnd]
  | cons b x ih =>
    change unframe (delimit [b] ++ DenseSAT.Converter.encSnd x) = b :: x
    unfold unframe at ih ⊢
    rw [blocks_frame, ih]
    rfl

-- From the canonical encoding of a pair `(c, d)` to the raw bit string `delimit c ++ d`.
private def preZip (s : List Bool) : List Bool :=
  delimit (unframe (field true false s)) ++ unframe (field false true s)

private theorem preZip_bitEncode (c d : List Bool) :
    preZip (bitEncode (c, d)) = delimit c ++ d := by
  change delimit (unframe (field true false (delimit (bitEncode c) ++ bitEncode d))) ++
    unframe (field false true (delimit (bitEncode c) ++ bitEncode d)) = _
  simp [field_delimit, unframe_bitEncode]

private theorem isPolyTime_preZip : IsPolyTime preZip :=
  polyAppend ((polyField true false).comp ((polyBlocks _ _ _).comp polyDelimit))
    ((polyField false true).comp (polyBlocks _ _ _))

-- The canonical encoding of a bit list, written by a finite-state scan.
private def frame : List Bool → List Bool :=
  scan (fun (_ : Unit) b => ((), [true, b, false])) (fun _ => []) ()

private theorem frame_eq (x : List Bool) : frame x = bitEncode x := by
  rw [DenseSAT.Converter.bitEncode_list]
  induction x with
  | nil => rfl
  | cons b x ih =>
    simp only [frame, scan] at ih ⊢
    rw [ih]
    rfl

-- A raw polynomial-time computation on canonical encodings computes `g` in polynomial time (as the
-- private `polyEncoded` of `StreamScan`).
private theorem isPolyTime_of_raw {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : List Bool → List Bool} (hf : IsPolyTime f) {g : α → β}
    (he : ∀ a, f (bitEncode a) = bitEncode (g a)) : IsPolyTime g := by
  obtain ⟨m⟩ := Preimage.raw_computable hf
  refine ⟨{ m with outputsFun := fun a => ?_ }⟩
  have h := m.outputsFun (bitEncode a)
  simp only [he] at h
  exact h

-- Bitwise XOR of a bit string with `n` zeros followed by a second bit string is computable in
-- polynomial time, for the canonical bitstring encodings.
theorem isPolyTime_zipWith_xor_replicate (n : ℕ) :
    IsPolyTime fun p : List Bool × List Bool =>
      List.zipWith xor p.1 (List.replicate n false ++ p.2) := by
  refine isPolyTime_of_raw (((isPolyTime_preZip.comp (isPolyTime_zipXorRaw n)).comp
    (polyScan _ _ _)) : IsPolyTime (frame ∘ zipXorRaw n ∘ preZip)) ?_
  rintro ⟨c, d⟩
  simp [preZip_bitEncode, zipXorRaw, splitDelim_delimit_append, frame_eq]

-- Bitwise XOR of two bit strings, truncated to the shorter one, is computable in polynomial time.
theorem isPolyTime_zipWith_xor :
    IsPolyTime fun p : List Bool × List Bool => List.zipWith xor p.1 p.2 := by
  simpa using isPolyTime_zipWith_xor_replicate 0

end Cslib.Complexity.PolynomialEncoding.ZipXor
