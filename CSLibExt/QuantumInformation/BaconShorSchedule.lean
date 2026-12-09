/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.QuantumInformation.PauliXZ
public import Mathlib.Data.Int.Interval
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum.Eq

/-!
# The period-four Bacon–Shor schedule

The horizontal checks apply `XX` and the vertical checks apply `ZZ` on the square lattice.
The round pattern uses Figs. 2 and 4 in the original numbering and starts at round zero.
For every square of side at least two, the schedule provides detector coverage in every
eight-round window. The matrices act on computational basis states indexed by bitstrings.

The schedule and its combinatorial proof are adapted from an earlier formalization of
M. S. Alam, J. Chen, and T. R. Scruby's paper *Bacon-Shor Board Games* (arXiv:2504.02749),
`FormalizedPapers/QuantumInformation/AlamEtAl2025/BaconShorBoardGames`. The producer of the
supplied legacy Lean material is unknown.
-/

@[expose] public section

open scoped BigOperators symmDiff

namespace MathlibExt.Quantum.PauliXZ

private lemma phase_injective : Function.Injective (fun s : ZMod 2 => (-1 : ℂ) ^ s.val) := by
  have cases_two : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
  have val_one : (1 : ZMod 2).val = 1 := by decide
  intro s t h
  rcases cases_two s with rfl | rfl <;> rcases cases_two t with rfl | rfl <;>
    first | rfl | norm_num [val_one] at h

/-- Two Pauli matrices commute exactly when the two cross dot products agree. -/
theorem commute_pauliXZ_iff {n : ℕ} (a b a' b' : Fin n → ZMod 2) :
    Commute (pauliXZ a b) (pauliXZ a' b') ↔ b ⬝ᵥ a' = b' ⬝ᵥ a := by
  change pauliXZ a b * pauliXZ a' b' = pauliXZ a' b' * pauliXZ a b ↔ _
  rw [pauliXZ_mul, pauliXZ_mul, add_comm a' a, add_comm b' b]
  refine ⟨fun h => phase_injective ?_, fun h => by rw [h]⟩
  have entry := congrFun (congrFun h (a + a')) 0
  simpa using entry

private lemma pauliXZ_zero {n : ℕ} :
    pauliXZ (0 : Fin n → ZMod 2) 0 = 1 := by
  ext y x
  simp [Matrix.one_apply]

/-- An ordered product of Pauli matrices is the matrix of the sum of the labels up to a
nonzero scalar. The list may contain repeated labels. -/
theorem list_prod_pauliXZ {n : ℕ} (labels : List ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    ∃ z : ℂ, z ≠ 0 ∧ (labels.map fun p => pauliXZ p.1 p.2).prod =
      z • pauliXZ labels.sum.1 labels.sum.2 := by
  induction labels with
  | nil => exact ⟨1, one_ne_zero, by simp [pauliXZ_zero]⟩
  | cons p labels ih =>
    obtain ⟨z, hz, h⟩ := ih
    refine ⟨z * (-1) ^ (p.2 ⬝ᵥ labels.sum.1).val,
      mul_ne_zero hz (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)), ?_⟩
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Prod.fst_add, Prod.snd_add]
    rw [h, Matrix.mul_smul, pauliXZ_mul, smul_smul]

private lemma pauliXZ_eq_smul_one_iff {n : ℕ} (a b : Fin n → ZMod 2) {z : ℂ} (hz : z ≠ 0) :
    pauliXZ a b = z • (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) ↔
      a = 0 ∧ b = 0 ∧ z = 1 := by
  constructor
  · intro h
    have entry := congrFun (congrFun h 0) 0
    simp only [pauliXZ_apply, zero_add, dotProduct_zero, ZMod.val_zero, pow_zero, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at entry
    have ha : a = 0 := by
      by_contra hne
      rw [ite_eq_right (Ne.symm hne)] at entry
      exact hz entry.symm
    subst a
    simp only [↓reduceIte] at entry
    have hz1 : z = 1 := entry.symm
    subst z
    refine ⟨rfl, ?_, rfl⟩
    funext i
    have diag := congrFun (congrFun h (Pi.single i 1)) (Pi.single i 1)
    apply phase_injective
    simpa [dotProduct_single_one] using diag
  · rintro ⟨rfl, rfl, rfl⟩
    simpa only [one_smul] using pauliXZ_zero

end MathlibExt.Quantum.PauliXZ

namespace MathlibExt.Quantum.PauliXZ.BaconShor

/-- A Bacon–Shor check. Use `h r c` for the horizontal `XX` check and `v r c` for the
vertical `ZZ` check starting at row `r`, column `c`. -/
inductive GridCheck where
  | h : ℤ → ℤ → GridCheck
  | v : ℤ → ℤ → GridCheck
  deriving DecidableEq

/-- The lattice labels used by the combinatorial proof comprise the `X`-part and its `Z`-part over `𝔽₂`. -/
private abbrev LatticePauli := ((ℤ × ℤ) → ZMod 2) × ((ℤ × ℤ) → ZMod 2)

/-- The qubit `q` lies in the `d × d` lattice. -/
def InSquare (d : ℕ) (q : ℤ × ℤ) : Prop :=
  0 ≤ q.1 ∧ q.1 < d ∧ 0 ≤ q.2 ∧ q.2 < d

/-- Both endpoints of the check lie in the `d × d` square. -/
def GridCheck.Valid (d : ℕ) : GridCheck → Prop
  | .h r c => 0 ≤ r ∧ r < d ∧ 0 ≤ c ∧ c + 1 < d
  | .v r c => 0 ≤ r ∧ r + 1 < d ∧ 0 ≤ c ∧ c < d

/-- The two qubits a check acts on. -/
def GridCheck.support : GridCheck → Finset (ℤ × ℤ)
  | .h r c => {(r, c), (r, c + 1)}
  | .v r c => {(r, c), (r + 1, c)}

/-- The label of a check in the combinatorial proof. -/
private def GridCheck.pauli : GridCheck → LatticePauli
  | .h r c => (fun q => if q.1 = r ∧ (q.2 = c ∨ q.2 = c + 1) then 1 else 0, 0)
  | .v r c => (0, fun q => if q.2 = c ∧ (q.1 = r ∨ q.1 = r + 1) then 1 else 0)

/-- `p` commutes with the check (symplectic form on the two qubits of the check). -/
private def CommutesWith (p : LatticePauli) : GridCheck → Prop
  | .h r c => p.2 (r, c) + p.2 (r, c + 1) = 0
  | .v r c => p.1 (r, c) + p.1 (r + 1, c) = 0

private def LabelDetector (S : ℕ → Finset GridCheck) (D : Finset (ℕ × GridCheck)) : Prop :=
  (∀ e ∈ D, e.2 ∈ S e.1) ∧
  (∀ t m, m ∈ S t →
    CommutesWith (∑ e ∈ D.filter (fun e => e.1 < t), e.2.pauli) m) ∧
  (∑ e ∈ D, e.2.pauli) = 0

/-- The weight of a detector: the sum of the weights of its measured checks. -/
def detectorWeight (D : Finset (ℕ × GridCheck)) : ℕ :=
  ∑ e ∈ D, e.2.support.card

/-- The support of a detector: the union of the supports of its measured checks. -/
def detectorSupport (D : Finset (ℕ × GridCheck)) : Finset (ℤ × ℤ) :=
  D.biUnion (fun e => e.2.support)

/-! ### The period-4 schedule of Figs. 2 and 4 -/

/-- Rounds (mod 4) in which a whole line is measured, for `XX` lines (edge columns `c`):
round `0` if `c ≡ 0, 3 (mod 4)` and round `2` otherwise. -/
private def fullPhase (c : ℤ) : ℕ := if c % 4 = 0 ∨ c % 4 = 3 then 0 else 2

/-- The round (mod 4) in which line `c` is measured completely: `XX` lines (`b = false`, edge
column `c`) in even rounds, `ZZ` lines (`b = true`, edge row `c`) in odd rounds. -/
private def phase (b : Bool) (c : ℤ) : ℕ := fullPhase c + b.toNat

/-- The positions (mod 4) along line `c` that are measured in the other round of the same type. -/
private def middleRow (b : Bool) (c : ℤ) : ℤ :=
  if c % 4 < 2 then (if b then 1 else 3) else (if b then 3 else 1)

/-- The check at position `r` of line `c` of type `b` is measured in round `t`. -/
private def lineMeasured (t : ℕ) (b : Bool) (r c : ℤ) : Prop :=
  t % 2 = b.toNat ∧ (t % 4 = phase b c ∨ (r - middleRow b c) % 4 = 0)

/-- The check meets the round pattern at time `t`, independently of the lattice boundary. -/
def GridCheck.Measured (t : ℕ) (e : GridCheck) : Prop :=
  let (vertical, position, line) := match e with
    | .h r c => (false, r, c)
    | .v r c => (true, c, r)
  let full := if line % 4 = 0 ∨ line % 4 = 3 then 0 else 2
  let middle : ℤ := if line % 4 < 2 then (if vertical then 1 else 3)
    else (if vertical then 3 else 1)
  t % 2 = vertical.toNat ∧ (t % 4 = full + vertical.toNat ∨ (position - middle) % 4 = 0)

instance (t : ℕ) : DecidablePred (GridCheck.Measured t) := fun e => by
  cases e <;> unfold GridCheck.Measured <;> dsimp <;> infer_instance

/-- The checks measured in round `t` on the `d × d` lattice. -/
def schedule (d : ℕ) (t : ℕ) : Finset GridCheck :=
  let rows := Finset.Ico (0 : ℤ) d
  let edges := Finset.Ico (0 : ℤ) ((d : ℤ) - 1)
  (((rows ×ˢ edges).image fun p => GridCheck.h p.1 p.2) ∪
    ((edges ×ˢ rows).image fun p => GridCheck.v p.1 p.2)).filter (GridCheck.Measured t)

/-- The `X`-type operator `∏_{r ∈ A} X_{r,c} X_{r,c+1}` on edge column `c`. -/
private def horizontalVector (c : ℤ) (A : Finset ℤ) : LatticePauli :=
  (fun q => if q.1 ∈ A ∧ (q.2 = c ∨ q.2 = c + 1) then 1 else 0, 0)

private lemma pauli_self_add (p : LatticePauli) : p + p = 0 := by
  ext q <;> simp [CharTwo.add_self_eq_zero]

private lemma horizontal_sum (c : ℤ) (A : Finset ℤ) :
    (∑ r ∈ A, (GridCheck.h r c).pauli) = horizontalVector c A := by
  apply Prod.ext
  · funext q
    by_cases h : q.2 = c ∨ q.2 = c + 1
    · simp [GridCheck.pauli, horizontalVector, h, Prod.fst_sum, Finset.sum_apply,
        Finset.sum_ite_eq]
    · simp [GridCheck.pauli, horizontalVector, h, Prod.fst_sum, Finset.sum_apply]
  · funext q
    simp [GridCheck.pauli, horizontalVector, Prod.snd_sum, Finset.sum_apply]

private lemma horizontal_symmDiff (c : ℤ) (A B : Finset ℤ) :
    horizontalVector c (A ∆ B) = horizontalVector c A + horizontalVector c B := by
  apply Prod.ext
  · funext q
    by_cases ha : q.1 ∈ A <;> by_cases hb : q.1 ∈ B <;>
      by_cases hc : q.2 = c ∨ q.2 = c + 1 <;>
      simp [horizontalVector, Finset.mem_symmDiff, ha, hb, hc,
        CharTwo.add_self_eq_zero]
  · rfl

private lemma horizontal_commutes_h (c : ℤ) (A : Finset ℤ) (r k : ℤ) :
    CommutesWith (horizontalVector c A) (.h r k) := by
  simp [CommutesWith, horizontalVector]

private lemma zero_commutes (e : GridCheck) : CommutesWith 0 e := by
  cases e <;> simp [CommutesWith]

private lemma horizontal_commutes_v (c : ℤ) (A : Finset ℤ) (r k : ℤ)
    (h : k = c ∨ k = c + 1 → (r ∈ A ↔ r + 1 ∈ A)) :
    CommutesWith (horizontalVector c A) (.v r k) := by
  by_cases hk : k = c ∨ k = c + 1
  · have hh := h hk
    by_cases hr : r ∈ A
    · have hs := hh.mp hr
      simp [CommutesWith, horizontalVector, hr, hs, hk, CharTwo.add_self_eq_zero]
    · have hs : r + 1 ∉ A := fun hs => hr (hh.mpr hs)
      simp [CommutesWith, horizontalVector, hr, hs, hk]
  · simp [CommutesWith, horizontalVector, hk]

private lemma check_weight (e : GridCheck) : e.support.card = 2 := by
  cases e with
  | h r c =>
    have h : (r, c) ≠ (r, c + 1) := by intro h; have := congrArg Prod.snd h; omega
    simp [GridCheck.support, h]
  | v r c =>
    have h : (r, c) ≠ (r + 1, c) := by intro h; have := congrArg Prod.fst h; omega
    simp [GridCheck.support, h]

theorem detectorWeight_eq_twice_card (D : Finset (ℕ × GridCheck)) :
    detectorWeight D = 2 * D.card := by
  simp [detectorWeight, check_weight, Nat.mul_comm]

/-- The check at position `r` of line `c`: `h r c` for `XX` lines (`b = false`) and `v c r` for
`ZZ` lines (`b = true`). -/
private def axisCheck (b : Bool) (r c : ℤ) : GridCheck :=
  if b then .v c r else .h r c

/-- The product of the checks of line `c` at the positions in `A`. -/
private def lineVector (b : Bool) (c : ℤ) (A : Finset ℤ) : LatticePauli :=
  if b then
    (0, fun q => if q.2 ∈ A ∧ (q.1 = c ∨ q.1 = c + 1) then 1 else 0)
  else horizontalVector c A

/-- The positions (mod 4) along line `c` where the opposite-type checks of round `t` cut it. -/
private def cutRow (t : ℕ) (b : Bool) (c : ℤ) : ℤ :=
  if b then
    if t % 4 = 2 then (if c % 4 < 2 then 1 else 4)
    else (if c % 4 < 2 then 2 else 3)
  else
    if t % 4 = 1 then (if c % 4 < 2 then 3 else 2)
    else (if c % 4 < 2 then 4 else 1)

/-- A round contains exactly the valid checks selected by its round pattern. -/
theorem mem_schedule {d t : ℕ} {e : GridCheck} :
    e ∈ schedule d t ↔ e.Valid d ∧ GridCheck.Measured t e := by
  cases e <;>
    simp [schedule, GridCheck.Valid, Finset.mem_image, Finset.mem_product, Finset.mem_Ico] <;>
    omega

private lemma measured_h (t : ℕ) (r c : ℤ) :
    GridCheck.Measured t (.h r c) ↔ lineMeasured t false r c := Iff.rfl

private lemma measured_v (t : ℕ) (r c : ℤ) :
    GridCheck.Measured t (.v r c) ↔ lineMeasured t true c r := Iff.rfl

private lemma schedule_valid (d t : ℕ) (e : GridCheck) (he : e ∈ schedule d t) : e.Valid d :=
  (mem_schedule.mp he).1

private lemma schedule_commuting (d t : ℕ) (e f : GridCheck)
    (he : e ∈ schedule d t) (hf : f ∈ schedule d t) : CommutesWith e.pauli f := by
  have he' := (mem_schedule.mp he).2
  have hf' := (mem_schedule.mp hf).2
  cases e <;> cases f
  · simp [GridCheck.pauli, CommutesWith]
  · simp only [measured_h, measured_v, lineMeasured, Bool.toNat_false, Bool.toNat_true] at he' hf'
    omega
  · simp only [measured_h, measured_v, lineMeasured, Bool.toNat_false, Bool.toNat_true] at he' hf'
    omega
  · simp [GridCheck.pauli, CommutesWith]

private lemma schedule_periodic (d t : ℕ) : schedule d (t + 4) = schedule d t := by
  ext e
  simp only [mem_schedule]
  have h4 : (t + 4) % 4 = t % 4 := by omega
  have h2 : (t + 4) % 2 = t % 2 := by omega
  cases e <;> simp [measured_h, measured_v, lineMeasured, h4, h2]

private lemma axis_valid (d : ℕ) (b : Bool) (r c : ℤ) :
    (axisCheck b r c).Valid d ↔ 0 ≤ r ∧ r < d ∧ 0 ≤ c ∧ c + 1 < d := by
  cases b <;> simp [axisCheck, GridCheck.Valid]
  tauto

private lemma axis_measured (t : ℕ) (b : Bool) (r c : ℤ) :
    GridCheck.Measured t (axisCheck b r c) ↔ lineMeasured t b r c := by
  cases b <;> rfl

private lemma axis_injective (b : Bool) (c : ℤ) : Function.Injective (fun r => axisCheck b r c) := by
  intro r s h
  cases b <;> simp_all [axisCheck]

private lemma line_sum (b : Bool) (c : ℤ) (A : Finset ℤ) :
    (∑ r ∈ A, (axisCheck b r c).pauli) = lineVector b c A := by
  cases b
  · simpa [axisCheck, lineVector] using horizontal_sum c A
  · apply Prod.ext
    · funext q
      simp [axisCheck, GridCheck.pauli, lineVector, Prod.fst_sum, Finset.sum_apply]
    · funext q
      by_cases h : q.1 = c ∨ q.1 = c + 1 <;>
        simp [axisCheck, GridCheck.pauli, lineVector, Prod.snd_sum, Finset.sum_apply,
          h, Finset.sum_ite_eq]

private lemma line_symmDiff (b : Bool) (c : ℤ) (A B : Finset ℤ) :
    lineVector b c (A ∆ B) = lineVector b c A + lineVector b c B := by
  cases b
  · exact horizontal_symmDiff c A B
  · apply Prod.ext
    · rfl
    · funext q
      by_cases ha : q.2 ∈ A <;> by_cases hb : q.2 ∈ B <;>
        by_cases hc : q.1 = c ∨ q.1 = c + 1 <;>
        simp [lineVector, Finset.mem_symmDiff, ha, hb, hc, CharTwo.add_self_eq_zero]

private lemma line_commutes_same (b : Bool) (c : ℤ) (A : Finset ℤ) (r k : ℤ) :
    CommutesWith (lineVector b c A) (axisCheck b r k) := by
  cases b <;> simp [axisCheck, CommutesWith, lineVector, horizontalVector]

private lemma line_commutes_opposite (b : Bool) (c : ℤ) (A : Finset ℤ) (r k : ℤ)
    (h : k = c ∨ k = c + 1 → (r ∈ A ↔ r + 1 ∈ A)) :
    CommutesWith (lineVector b c A) (axisCheck (!b) k r) := by
  cases b
  · exact horizontal_commutes_v c A r k h
  · by_cases hk : k = c ∨ k = c + 1
    · have hh := h hk
      by_cases hr : r ∈ A
      · have hs := hh.mp hr
        simp [axisCheck, CommutesWith, lineVector, hr, hs, hk, CharTwo.add_self_eq_zero]
      · have hs : r + 1 ∉ A := fun hs => hr (hh.mpr hs)
        simp [axisCheck, CommutesWith, lineVector, hr, hs, hk]
    · simp [axisCheck, CommutesWith, lineVector, hk]

private lemma phase_lt (b : Bool) (c : ℤ) : phase b c < 4 := by
  cases b <;> simp only [phase, fullPhase, Bool.toNat_false, Bool.toNat_true] <;>
    split_ifs <;> omega

private lemma phase_parity (b : Bool) (c : ℤ) : phase b c % 2 = b.toNat := by
  cases b <;> simp only [phase, fullPhase, Bool.toNat_false, Bool.toNat_true] <;>
    split_ifs <;> omega

private lemma full_measured (t : ℕ) (b : Bool) (r c : ℤ) (ht : t % 4 = phase b c) :
    lineMeasured t b r c := by
  have hp := phase_parity b c
  refine ⟨?_, Or.inl ht⟩
  omega

private lemma opposite_avoids_cut (d t : ℕ) (b : Bool) (c r k : ℤ)
    (hk : k = c ∨ k = c + 1)
    (hv : (axisCheck (!b) k r).Valid d)
    (hm : lineMeasured t (!b) k r) :
    (r + 1 - cutRow t b c) % 4 ≠ 0 := by
  have hv' := (axis_valid d (!b) k r).mp hv
  cases b <;>
    simp only [Bool.not_false, Bool.not_true, lineMeasured, phase, fullPhase,
      middleRow, cutRow, Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true,
      ite_false, ite_true, Nat.add_zero] at hm ⊢ <;>
    split_ifs at hm ⊢ <;> omega

/-- The window of at most 4 consecutive positions `[l, l + 4)` inside the lattice. -/
private def rowWindow (d : ℕ) (l : ℤ) : Finset ℤ :=
  (Finset.Ico l (l + 4)).filter (fun r => 0 ≤ r ∧ r < d)

private lemma mem_rowWindow (d : ℕ) (l r : ℤ) :
    r ∈ rowWindow d l ↔ l ≤ r ∧ r < l + 4 ∧ 0 ≤ r ∧ r < d := by
  simp only [rowWindow, Finset.mem_filter, Finset.mem_Ico]
  tauto

private lemma window_card (d : ℕ) (l : ℤ) : (rowWindow d l).card ≤ 4 := by
  calc
    _ ≤ (Finset.Ico l (l + 4)).card := Finset.card_filter_le _ _
    _ = 4 := by simp [Int.card_Ico]

private lemma window_cut (d : ℕ) (l a r : ℤ) (hl : (l - a) % 4 = 0)
    (hr : 0 ≤ r ∧ r + 1 < d) (h : (r + 1 - a) % 4 ≠ 0) :
    r ∈ rowWindow d l ↔ r + 1 ∈ rowWindow d l := by
  simp only [mem_rowWindow]
  omega

/-- The shift of the window between the first and the last measurement of a detector. -/
private def drift (c : ℤ) : ℤ := if c % 2 = 0 then 1 else -1

/-- The alignment (mod 4) of the first window of a detector on line `c`. -/
private def firstCut (b : Bool) (c : ℤ) : ℤ :=
  middleRow b c + if c % 2 = 0 then 0 else 1

private lemma drift_cases (c : ℤ) : drift c = 1 ∨ drift c = -1 := by
  unfold drift
  split_ifs <;> simp

private lemma first_cut_eq (a : ℕ) (b : Bool) (c : ℤ) (ha : a % 4 = phase b c) :
    cutRow (a + 1) b c = firstCut b c := by
  cases b <;>
    simp only [phase, fullPhase, cutRow, firstCut, middleRow,
      Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, ite_false, ite_true,
      Nat.add_zero] at ha ⊢ <;>
    split_ifs at ha ⊢ <;> omega

private lemma second_cut_eq (a : ℕ) (b : Bool) (c : ℤ) (ha : a % 4 = phase b c) :
    cutRow (a + 3) b c = firstCut b c + drift c := by
  cases b <;>
    simp only [phase, fullPhase, cutRow, firstCut, middleRow, drift,
      Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, ite_false, ite_true,
      Nat.add_zero] at ha ⊢ <;>
    split_ifs at ha ⊢ <;> omega

private lemma window_change_subset (d : ℕ) (l s : ℤ) (hs : s = 1 ∨ s = -1) :
    rowWindow d l ∆ rowWindow d (l + s) ⊆
      {min l (l + s), min l (l + s) + 4} := by
  intro r hr
  simp only [Finset.mem_symmDiff, mem_rowWindow] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hs with rfl | rfl <;> omega

private lemma window_change_card (d : ℕ) (l s : ℤ) (hs : s = 1 ∨ s = -1) :
    (rowWindow d l ∆ rowWindow d (l + s)).card ≤ 2 := by
  have h := Finset.card_le_card (window_change_subset d l s hs)
  have hn : min l (l + s) ≠ min l (l + s) + 4 := by omega
  simpa [hn] using h

private lemma change_measured (d a : ℕ) (b : Bool) (c l r : ℤ)
    (ha : a % 4 = phase b c) (hl : (l - firstCut b c) % 4 = 0)
    (hr : r ∈ rowWindow d l ∆ rowWindow d (l + drift c)) :
    lineMeasured (a + 2) b r c := by
  have hp := phase_parity b c
  have hs := window_change_subset d l (drift c) (drift_cases c) hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  refine ⟨by omega, Or.inr ?_⟩
  unfold firstCut at hl
  unfold drift at hs
  split_ifs at hl hs <;> omega

private lemma window_commutes (d t : ℕ) (b : Bool) (c l : ℤ)
    (hl : (l - cutRow t b c) % 4 = 0) :
    ∀ e ∈ schedule d t, CommutesWith (lineVector b c (rowWindow d l)) e := by
  intro e he
  have hv := mem_schedule.mp he
  cases b
  · cases e with
    | h r k => exact line_commutes_same false c _ r k
    | v r k =>
      apply line_commutes_opposite false c _ r k
      intro hk
      apply window_cut d l (cutRow t false c) r hl
      · simp only [GridCheck.Valid] at hv
        omega
      · exact opposite_avoids_cut d t false c r k hk hv.1 hv.2
  · cases e with
    | h r k =>
      apply line_commutes_opposite true c _ k r
      intro hk
      apply window_cut d l (cutRow t true c) k hl
      · simp only [GridCheck.Valid] at hv
        omega
      · exact opposite_avoids_cut d t true c k r hk hv.1 hv.2
    | v r k => exact line_commutes_same true c _ k r

/-- The events measuring the checks of line `c` at positions in `A` in round `t`. -/
private def eventLayer (t : ℕ) (b : Bool) (c : ℤ) (A : Finset ℤ) : Finset (ℕ × GridCheck) :=
  A.image (fun r => (t, axisCheck b r c))

/-- The detector events: window `A` in round `a`, the boundary `A ∆ B` in round `a + 2`, and
window `B` in round `a + 4`. -/
private def history (a : ℕ) (b : Bool) (c : ℤ) (A B : Finset ℤ) : Finset (ℕ × GridCheck) :=
  eventLayer a b c A ∪ eventLayer (a + 2) b c (A ∆ B) ∪ eventLayer (a + 4) b c B

private lemma layer_sum (t : ℕ) (b : Bool) (c : ℤ) (A : Finset ℤ) :
    (∑ e ∈ eventLayer t b c A, e.2.pauli) = lineVector b c A := by
  rw [eventLayer, Finset.sum_image]
  · exact line_sum b c A
  · intro r _ s _ hrs
    exact axis_injective b c (congrArg Prod.snd hrs)

private lemma layer_disjoint (s t : ℕ) (b : Bool) (c : ℤ) (A B : Finset ℤ) (hst : s ≠ t) :
    Disjoint (eventLayer s b c A) (eventLayer t b c B) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp he
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hf
  exact hst (congrArg Prod.fst (hr.trans hu.symm))

private lemma history_sum (a : ℕ) (b : Bool) (c : ℤ) (A B : Finset ℤ) :
    (∑ e ∈ history a b c A B, e.2.pauli) = 0 := by
  have h02 := layer_disjoint a (a + 2) b c A (A ∆ B) (by omega)
  have h04 := layer_disjoint a (a + 4) b c A B (by omega)
  have h24 := layer_disjoint (a + 2) (a + 4) b c (A ∆ B) B (by omega)
  rw [history, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨h04, h24⟩),
    Finset.sum_union h02, layer_sum, layer_sum, layer_sum, line_symmDiff]
  rw [← add_assoc, pauli_self_add, zero_add, pauli_self_add]

private lemma layer_filter (s t : ℕ) (b : Bool) (c : ℤ) (A : Finset ℤ) :
    (eventLayer s b c A).filter (fun e => e.1 < t) =
      if s < t then eventLayer s b c A else ∅ := by
  unfold eventLayer
  rw [Finset.filter_image]
  by_cases h : s < t <;> simp [h]

private lemma history_prefix (a t : ℕ) (b : Bool) (c : ℤ) (A B : Finset ℤ) :
    (∑ e ∈ (history a b c A B).filter (fun e => e.1 < t), e.2.pauli) =
      if t ≤ a then 0 else if t ≤ a + 2 then lineVector b c A
      else if t ≤ a + 4 then lineVector b c B else 0 := by
  by_cases h0 : t ≤ a
  · simp [history, Finset.filter_union, layer_filter, h0, show ¬a < t by omega,
      show ¬a + 2 < t by omega, show ¬a + 4 < t by omega]
  · by_cases h2 : t ≤ a + 2
    · simp [history, Finset.filter_union, layer_filter, h0, h2, show a < t by omega,
        show ¬a + 2 < t by omega, show ¬a + 4 < t by omega, layer_sum]
    · by_cases h4 : t ≤ a + 4
      · simp only [history, Finset.filter_union, layer_filter,
          ite_eq_left (show a < t by omega), ite_eq_left (show a + 2 < t by omega),
          ite_eq_right (show ¬a + 4 < t by omega), Finset.union_empty,
          ite_eq_right h0, ite_eq_right h2, ite_eq_left h4]
        rw [Finset.sum_union (layer_disjoint a (a + 2) b c A (A ∆ B) (by omega)),
          layer_sum, layer_sum, line_symmDiff, ← add_assoc, pauli_self_add, zero_add]
      · simp only [history, Finset.filter_union, layer_filter,
          ite_eq_left (show a < t by omega), ite_eq_left (show a + 2 < t by omega),
          ite_eq_left (show a + 4 < t by omega), ite_eq_right h0, ite_eq_right h2, ite_eq_right h4]
        exact history_sum a b c A B

private lemma history_card (a : ℕ) (b : Bool) (c : ℤ) (A B : Finset ℤ) :
    (history a b c A B).card ≤ A.card + (A ∆ B).card + B.card := by
  have h1 := Finset.card_union_le (eventLayer a b c A) (eventLayer (a + 2) b c (A ∆ B))
  have h2 := Finset.card_union_le
    (eventLayer a b c A ∪ eventLayer (a + 2) b c (A ∆ B)) (eventLayer (a + 4) b c B)
  have hA : (eventLayer a b c A).card ≤ A.card := Finset.card_image_le
  have hAB : (eventLayer (a + 2) b c (A ∆ B)).card ≤ (A ∆ B).card := Finset.card_image_le
  have hB : (eventLayer (a + 4) b c B).card ≤ B.card := Finset.card_image_le
  unfold history
  omega

private lemma history_detector (S : ℕ → Finset GridCheck) (a : ℕ) (b : Bool) (c : ℤ)
    (A B : Finset ℤ)
    (hA : ∀ r ∈ A, axisCheck b r c ∈ S a)
    (hAB : ∀ r ∈ A ∆ B, axisCheck b r c ∈ S (a + 2))
    (hB : ∀ r ∈ B, axisCheck b r c ∈ S (a + 4))
    (hAc : ∀ t, a < t → t ≤ a + 2 → ∀ e ∈ S t, CommutesWith (lineVector b c A) e)
    (hBc : ∀ t, a + 2 < t → t ≤ a + 4 → ∀ e ∈ S t, CommutesWith (lineVector b c B) e) :
    LabelDetector S (history a b c A B) := by
  refine ⟨?_, ?_, history_sum a b c A B⟩
  · intro e he
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_union.mp he with he | he
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp he
        exact hA r hr
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp he
        exact hAB r hr
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp he
      exact hB r hr
  · intro t e he
    rw [history_prefix]
    split_ifs with h0 h2 h4
    · exact zero_commutes e
    · exact hAc t (by omega) h2 e he
    · exact hBc t (by omega) h4 e he
    · exact zero_commutes e

private lemma same_parity_commutes (d t : ℕ) (b : Bool) (c : ℤ) (A : Finset ℤ)
    (ht : t % 2 = b.toNat) :
    ∀ e ∈ schedule d t, CommutesWith (lineVector b c A) e := by
  intro e he
  have hm := (mem_schedule.mp he).2
  cases b
  · cases e with
    | h r k => exact line_commutes_same false c A r k
    | v r k =>
      simp only [measured_v, lineMeasured, Bool.toNat_true, Bool.toNat_false] at ht hm
      omega
  · cases e with
    | h r k =>
      simp only [measured_h, lineMeasured, Bool.toNat_true, Bool.toNat_false] at ht hm
      omega
    | v r k => exact line_commutes_same true c A k r

private lemma window_history_detector (d a : ℕ) (b : Bool) (c l : ℤ)
    (hc : 0 ≤ c ∧ c + 1 < d) (ha : a % 4 = phase b c)
    (hl : (l - firstCut b c) % 4 = 0) :
    LabelDetector (schedule d)
      (history a b c (rowWindow d l) (rowWindow d (l + drift c))) := by
  apply history_detector
  · intro r hr
    have h := (mem_rowWindow d l r).mp hr
    apply mem_schedule.mpr
    exact ⟨(axis_valid d b r c).mpr ⟨h.2.2.1, h.2.2.2, hc⟩,
      (axis_measured a b r c).mpr (full_measured a b r c ha)⟩
  · intro r hr
    have hvalid : 0 ≤ r ∧ r < d := by
      rcases Finset.mem_symmDiff.mp hr with hr | hr
      · exact ((mem_rowWindow d l r).mp hr.1).2.2
      · exact ((mem_rowWindow d (l + drift c) r).mp hr.1).2.2
    apply mem_schedule.mpr
    exact ⟨(axis_valid d b r c).mpr ⟨hvalid.1, hvalid.2, hc⟩,
      (axis_measured (a + 2) b r c).mpr (change_measured d a b c l r ha hl hr)⟩
  · intro r hr
    have h := (mem_rowWindow d (l + drift c) r).mp hr
    apply mem_schedule.mpr
    have ha4 : (a + 4) % 4 = phase b c := by omega
    exact ⟨(axis_valid d b r c).mpr ⟨h.2.2.1, h.2.2.2, hc⟩,
      (axis_measured (a + 4) b r c).mpr (full_measured (a + 4) b r c ha4)⟩
  · intro t ht ht' e he
    have hp := phase_parity b c
    have htt : t = a + 1 ∨ t = a + 2 := by omega
    rcases htt with rfl | rfl
    · apply window_commutes d (a + 1) b c l _ e he
      simpa only [first_cut_eq a b c ha] using hl
    · exact same_parity_commutes d (a + 2) b c _ (by omega) e he
  · intro t ht ht' e he
    have hp := phase_parity b c
    have htt : t = a + 3 ∨ t = a + 4 := by omega
    rcases htt with rfl | rfl
    · apply window_commutes d (a + 3) b c (l + drift c) _ e he
      rw [second_cut_eq a b c ha]
      simpa only [add_sub_add_right_eq_sub] using hl
    · exact same_parity_commutes d (a + 4) b c _ (by omega) e he

private lemma window_history_weight (d a : ℕ) (b : Bool) (c l : ℤ) :
    detectorWeight (history a b c (rowWindow d l) (rowWindow d (l + drift c))) ≤ 20 := by
  have h := history_card a b c (rowWindow d l) (rowWindow d (l + drift c))
  have hA := window_card d l
  have hB := window_card d (l + drift c)
  have hAB := window_change_card d l (drift c) (drift_cases c)
  rw [detectorWeight_eq_twice_card]
  omega

private lemma history_contains_first (a : ℕ) (b : Bool) (c r : ℤ) (A B : Finset ℤ) (hr : r ∈ A) :
    (a, axisCheck b r c) ∈ history a b c A B := by
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨r, hr, rfl⟩

private lemma history_time_bound (a : ℕ) (b : Bool) (c : ℤ) (A B : Finset ℤ)
    (e : ℕ × GridCheck) (he : e ∈ history a b c A B) : a ≤ e.1 ∧ e.1 ≤ a + 4 := by
  rcases Finset.mem_union.mp he with he | he
  · rcases Finset.mem_union.mp he with he | he <;>
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he <;> simp
  · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he
    simp

/-- Every check of the lattice belongs to a detector of weight `≤ 20` whose events all lie in the
rounds `[N, N + 7]`, for every `N`. -/
private lemma all_checks_have_detectors (d N : ℕ) (b : Bool) (r c : ℤ)
    (hv : (axisCheck b r c).Valid d) :
    ∃ D : Finset (ℕ × GridCheck), LabelDetector (schedule d) D ∧ detectorWeight D ≤ 20 ∧
      (∀ e ∈ D, N ≤ e.1 ∧ e.1 ≤ N + 7) ∧ ∃ a, (a, axisCheck b r c) ∈ D := by
  have hv' := (axis_valid d b r c).mp hv
  let l := r - (r - firstCut b c) % 4
  have hl : (l - firstCut b c) % 4 = 0 := by dsimp [l]; omega
  have hr : r ∈ rowWindow d l := by
    rw [mem_rowWindow]
    dsimp [l]
    omega
  let a := N + (phase b c + 4 - N % 4) % 4
  have hp := phase_lt b c
  have ha : a % 4 = phase b c := by dsimp [a]; omega
  refine ⟨history a b c (rowWindow d l) (rowWindow d (l + drift c)),
    window_history_detector d a b c l hv'.2.2 ha hl,
    window_history_weight d a b c l, ?_, a, history_contains_first a b c r _ _ hr⟩
  intro e he
  have h := history_time_bound a b c _ _ e he
  dsimp [a] at h
  omega

private lemma checks_cover_iff (d : ℕ) :
    (∀ q, InSquare d q → ∃ e : GridCheck, e.Valid d ∧ q ∈ e.support) ↔ d ≠ 1 := by
  constructor
  · intro h hd
    subst d
    obtain ⟨e, he, _⟩ := h (0, 0) (by simp [InSquare])
    cases e <;> simp only [GridCheck.Valid, Nat.cast_one] at he <;> omega
  · intro hd q hq
    have hd' : 2 ≤ d := by have h := hq.1; have h' := hq.2.1; omega
    let c := if q.2 + 1 < (d : ℤ) then q.2 else q.2 - 1
    have hc : 0 ≤ c ∧ c + 1 < d := by
      dsimp [c]
      unfold InSquare at hq
      split_ifs <;> omega
    refine ⟨GridCheck.h q.1 c, ⟨hq.1, hq.2.1, hc⟩, ?_⟩
    have hq' : q.2 = c ∨ q.2 = c + 1 := by
      dsimp [c]
      split_ifs <;> omega
    simp only [GridCheck.support, Finset.mem_insert, Finset.mem_singleton]
    exact hq'.imp (fun h => Prod.ext rfl h) (fun h => Prod.ext rfl h)

/-- Every qubit of the lattice lies in the support of a detector of weight `≤ 20` whose events all
lie in the rounds `[N, N + 7]`, for every `N` (spacetime coverage). -/
private lemma all_qubits_have_detectors (d N : ℕ) (hd : d ≠ 1) (q : ℤ × ℤ) (hq : InSquare d q) :
    ∃ D : Finset (ℕ × GridCheck), LabelDetector (schedule d) D ∧ detectorWeight D ≤ 20 ∧
      (∀ e ∈ D, N ≤ e.1 ∧ e.1 ≤ N + 7) ∧ q ∈ detectorSupport D := by
  obtain ⟨e, hv, hqe⟩ := (checks_cover_iff d).mpr hd q hq
  have hex : ∃ D : Finset (ℕ × GridCheck), LabelDetector (schedule d) D ∧
      detectorWeight D ≤ 20 ∧ (∀ e ∈ D, N ≤ e.1 ∧ e.1 ≤ N + 7) ∧ ∃ a, (a, e) ∈ D := by
    cases e with
    | h r c => exact all_checks_have_detectors d N false r c hv
    | v r c => exact all_checks_have_detectors d N true c r hv
  obtain ⟨D, hD, hw, ht, a, he⟩ := hex
  exact ⟨D, hD, hw, ht, Finset.mem_biUnion.mpr ⟨(a, e), he, hqe⟩⟩

/-- The schedule measures each check of the lattice at least once in every window of four rounds. -/
private lemma measured_every_period (d : ℕ) (e : GridCheck) (hv : e.Valid d) (N : ℕ) :
    ∃ t, N ≤ t ∧ t < N + 4 ∧ e ∈ schedule d t := by
  have hm : ∀ b r c, (axisCheck b r c).Valid d →
      ∃ t, N ≤ t ∧ t < N + 4 ∧ axisCheck b r c ∈ schedule d t := by
    intro b r c he
    have hp := phase_lt b c
    let t := N + (phase b c + 4 - N % 4) % 4
    have ht : N ≤ t ∧ t < N + 4 ∧ t % 4 = phase b c := by dsimp [t]; omega
    refine ⟨t, ht.1, ht.2.1, mem_schedule.mpr ⟨he, ?_⟩⟩
    exact (axis_measured t b r c).mpr (full_measured t b r c ht.2.2)
  cases e with
  | h r c => exact hm false r c hv
  | v r c => exact hm true c r hv

/-- The period is exactly 4: rounds 0 and 2 differ (the check `h 0 0` is measured in round 0 only),
so neither 1 nor 2 is a period. -/
private lemma schedule_zero_ne_two (d : ℕ) (hd : 2 ≤ d) : schedule d 0 ≠ schedule d 2 := by
  intro h
  have h0 : GridCheck.h 0 0 ∈ schedule d 0 :=
    mem_schedule.mpr ⟨⟨le_rfl, by omega, le_rfl, by omega⟩, by decide⟩
  rw [h] at h0
  have := (mem_schedule.mp h0).2
  revert this
  decide


private def gridPoint (d : ℕ) (i : Fin (d * d)) : ℤ × ℤ :=
  let q := (finProdFinEquiv (m := d) (n := d)).symm i
  (q.1.val, q.2.val)

/-- The Atlas Pauli matrix for a check, with qubits indexed row by row. For a check outside the
lattice only its endpoints inside the square contribute. -/
noncomputable def GridCheck.operator (d : ℕ) (e : GridCheck) :
    Matrix (Fin (d * d) → ZMod 2) (Fin (d * d) → ZMod 2) ℂ :=
  let onEndpoints : Fin (d * d) → ZMod 2 := fun i =>
    let q := (finProdFinEquiv (m := d) (n := d)).symm i
    if ((q.1.val : ℤ), (q.2.val : ℤ)) ∈ e.support then 1 else 0
  match e with
  | .h _ _ => pauliXZ onEndpoints 0
  | .v _ _ => pauliXZ 0 onEndpoints

private def restrictLabels (d : ℕ) : LatticePauli →+
    ((Fin (d * d) → ZMod 2) × (Fin (d * d) → ZMod 2)) where
  toFun p := (p.1 ∘ gridPoint d, p.2 ∘ gridPoint d)
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma gridPoint_injective (d : ℕ) : Function.Injective (gridPoint d) := by
  intro i j h
  apply (finProdFinEquiv (m := d) (n := d)).symm.injective
  apply Prod.ext
  · apply Fin.ext
    have he := congrArg Prod.fst h
    exact Int.ofNat_inj.mp he
  · apply Fin.ext
    have he := congrArg Prod.snd h
    exact Int.ofNat_inj.mp he

private lemma exists_gridPoint {d : ℕ} {q : ℤ × ℤ} (hq : InSquare d q) :
    ∃ i, gridPoint d i = q := by
  obtain ⟨r, c⟩ := q
  obtain ⟨hr, hrd, hc, hcd⟩ := hq
  lift r to ℕ using hr
  lift c to ℕ using hc
  change (r : ℤ) < d at hrd
  have hrf : r < d := by exact_mod_cast hrd
  change (c : ℤ) < d at hcd
  have hcf : c < d := by exact_mod_cast hcd
  exact ⟨finProdFinEquiv (⟨r, hrf⟩, ⟨c, hcf⟩), by simp [gridPoint]⟩

private lemma checkLabels_h (r c : ℤ) :
    (GridCheck.h r c).pauli =
      (fun q => if q = (r, c) ∨ q = (r, c + 1) then 1 else 0, 0) := by
  apply Prod.ext
  · funext q
    rcases q with ⟨qr, qc⟩
    simp [GridCheck.pauli, and_or_left]
  · rfl

private lemma checkLabels_v (r c : ℤ) :
    (GridCheck.v r c).pauli =
      (0, fun q => if q = (r, c) ∨ q = (r + 1, c) then 1 else 0) := by
  apply Prod.ext
  · rfl
  · funext q
    rcases q with ⟨qr, qc⟩
    simp [GridCheck.pauli, and_or_left, and_comm]

private lemma operator_eq_pauliXZ (d : ℕ) (e : GridCheck) :
    e.operator d = pauliXZ (restrictLabels d e.pauli).1 (restrictLabels d e.pauli).2 := by
  cases e <;>
    simp [GridCheck.operator, GridCheck.support, restrictLabels, gridPoint, Function.comp_def,
      checkLabels_h, checkLabels_v] <;> rfl

private lemma dotProduct_endpoints {d : ℕ} (f : (ℤ × ℤ) → ZMod 2) {u v : ℤ × ℤ}
    (hu : InSquare d u) (hv : InSquare d v) (hne : u ≠ v) :
    (f ∘ gridPoint d) ⬝ᵥ
      (fun i => if gridPoint d i = u ∨ gridPoint d i = v then 1 else 0) = f u + f v := by
  obtain ⟨i, rfl⟩ := exists_gridPoint hu
  obtain ⟨j, rfl⟩ := exists_gridPoint hv
  have hij : i ≠ j := fun h => hne (congrArg _ h)
  simp only [dotProduct, (gridPoint_injective d).eq_iff, Function.comp_apply]
  rw [Finset.sum_eq_add i j hij]
  · simp
  · intro k _ hk
    simp [hk.1, hk.2]
  · simp
  · simp

private lemma labels_commute_iff (d : ℕ) (p : LatticePauli) (e : GridCheck) (he : e.Valid d) :
    CommutesWith p e ↔
      Commute (pauliXZ (restrictLabels d p).1 (restrictLabels d p).2) (e.operator d) := by
  rw [operator_eq_pauliXZ, commute_pauliXZ_iff]
  cases e with
  | h r c =>
    obtain ⟨hr₀, hr, hc₀, hc⟩ := he
    have hu : InSquare d (r, c) := ⟨hr₀, hr, hc₀, by omega⟩
    have hv : InSquare d (r, c + 1) := ⟨hr₀, hr, by omega, hc⟩
    have hne : (r, c) ≠ (r, c + 1) := by simp
    simp only [CommutesWith, checkLabels_h, restrictLabels, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    change _ ↔ (p.2 ∘ gridPoint d) ⬝ᵥ
      (fun i => if gridPoint d i = (r, c) ∨ gridPoint d i = (r, c + 1) then 1 else 0) = 0 ⬝ᵥ _
    rw [zero_dotProduct, dotProduct_endpoints _ hu hv hne]
  | v r c =>
    obtain ⟨hr₀, hr, hc₀, hc⟩ := he
    have hu : InSquare d (r, c) := ⟨hr₀, by omega, hc₀, hc⟩
    have hv : InSquare d (r + 1, c) := ⟨by omega, hr, hc₀, hc⟩
    have hne : (r, c) ≠ (r + 1, c) := by simp
    simp only [CommutesWith, checkLabels_v, restrictLabels, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    change _ ↔ _ ⬝ᵥ 0 =
      (fun i => if gridPoint d i = (r, c) ∨ gridPoint d i = (r + 1, c) then 1 else 0) ⬝ᵥ
        (p.1 ∘ gridPoint d)
    rw [dotProduct_zero, dotProduct_comm, dotProduct_endpoints _ hu hv hne, eq_comm]

private lemma checkLabels_outside {d : ℕ} (e : GridCheck) (he : e.Valid d)
    {q : ℤ × ℤ} (hq : ¬ InSquare d q) : e.pauli.1 q = 0 ∧ e.pauli.2 q = 0 := by
  cases e with
  | h r c =>
    obtain ⟨hr₀, hr, hc₀, hc⟩ := he
    rw [checkLabels_h]
    have hn : ¬ (q = (r, c) ∨ q = (r, c + 1)) := by
      rintro (rfl | rfl) <;> exact hq ⟨hr₀, hr, by omega, by omega⟩
    exact ⟨ite_eq_right hn, rfl⟩
  | v r c =>
    obtain ⟨hr₀, hr, hc₀, hc⟩ := he
    rw [checkLabels_v]
    have hn : ¬ (q = (r, c) ∨ q = (r + 1, c)) := by
      rintro (rfl | rfl) <;> exact hq ⟨by omega, by omega, hc₀, hc⟩
    exact ⟨rfl, ite_eq_right hn⟩

private lemma restrictLabels_sum_eq_zero_iff {d : ℕ} (D : Finset (ℕ × GridCheck))
    (hD : ∀ e ∈ D, e.2.Valid d) :
    restrictLabels d (∑ e ∈ D, e.2.pauli) = 0 ↔ (∑ e ∈ D, e.2.pauli) = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ map_zero _⟩
  have hparts := Prod.mk.inj h
  apply Prod.ext <;> funext q
  · by_cases hq : InSquare d q
    · obtain ⟨i, rfl⟩ := exists_gridPoint hq
      exact congrFun hparts.1 i
    · rw [Prod.fst_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun e he => (checkLabels_outside e.2 (hD e he) hq).1
  · by_cases hq : InSquare d q
    · obtain ⟨i, rfl⟩ := exists_gridPoint hq
      exact congrFun hparts.2 i
    · rw [Prod.snd_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun e he => (checkLabels_outside e.2 (hD e he) hq).2

/-- A detector consists of scheduled events. Every ordered product of its events strictly
before a round commutes with every check in that round. The ordered product of all its
events is a nonzero scalar times the identity. Quantifying over enumerations also allows
any order for the events within a round. -/
def IsDetector (d : ℕ) (S : ℕ → Finset GridCheck) (D : Finset (ℕ × GridCheck)) : Prop :=
  (∀ e ∈ D, e.2 ∈ S e.1) ∧
  (∀ t m, m ∈ S t → ∀ l : List (ℕ × GridCheck),
    l.Nodup → l.toFinset = D.filter (fun e => e.1 < t) →
      Commute (l.map fun e => e.2.operator d).prod (m.operator d)) ∧
  (∀ l : List (ℕ × GridCheck), l.Nodup → l.toFinset = D →
    ∃ z : ℂ, z ≠ 0 ∧ (l.map fun e => e.2.operator d).prod = z • 1)

private lemma event_prod (d : ℕ) (D : Finset (ℕ × GridCheck)) (l : List (ℕ × GridCheck))
    (hl : l.Nodup) (hD : l.toFinset = D) :
    ∃ z : ℂ, z ≠ 0 ∧ (l.map fun e => e.2.operator d).prod =
      z • pauliXZ (restrictLabels d (∑ e ∈ D, e.2.pauli)).1
        (restrictLabels d (∑ e ∈ D, e.2.pauli)).2 := by
  obtain ⟨z, hz, h⟩ := list_prod_pauliXZ (l.map fun e => restrictLabels d e.2.pauli)
  rw [List.map_map] at h
  have hsum := List.sum_toFinset (fun (e : ℕ × GridCheck) => restrictLabels d e.2.pauli) hl
  rw [hD, ← map_sum] at hsum
  refine ⟨z, hz, ?_⟩
  simpa only [← hsum, Function.comp_def, operator_eq_pauliXZ] using h

private lemma event_prod_proportional_iff {d : ℕ} {D : Finset (ℕ × GridCheck)}
    (hvalid : ∀ e ∈ D, e.2.Valid d) {l : List (ℕ × GridCheck)}
    (hl : l.Nodup) (hD : l.toFinset = D) :
    (∃ z : ℂ, z ≠ 0 ∧ (l.map fun e => e.2.operator d).prod = z • 1) ↔
      (∑ e ∈ D, e.2.pauli) = 0 := by
  obtain ⟨phase, hp, heq⟩ := event_prod d D l hl hD
  rw [heq, ← restrictLabels_sum_eq_zero_iff D hvalid]
  set p := restrictLabels d (∑ e ∈ D, e.2.pauli)
  constructor
  · rintro ⟨z, hz, h⟩
    have he : pauliXZ p.1 p.2 = (phase⁻¹ * z) • 1 := by
      simpa [smul_smul, inv_mul_cancel₀ hp] using
        congrArg (fun M => phase⁻¹ • M) h
    obtain ⟨hx, hz, _⟩ := (pauliXZ_eq_smul_one_iff _ _ (mul_ne_zero (inv_ne_zero hp) hz)).mp he
    exact Prod.ext hx hz
  · rintro h
    exact ⟨phase, hp, by rw [h]; exact congrArg (phase • ·) pauliXZ_zero⟩

private lemma labelDetector_iff_isDetector {d : ℕ} {S : ℕ → Finset GridCheck}
    (hvalid : ∀ t e, e ∈ S t → e.Valid d) (D : Finset (ℕ × GridCheck)) :
    LabelDetector S D ↔ IsDetector d S D := by
  constructor
  · rintro ⟨hmem, hcomm, hzero⟩
    refine ⟨hmem, ?_, fun l hl he =>
      (event_prod_proportional_iff (fun e hm => hvalid _ _ (hmem e hm)) hl he).mpr hzero⟩
    intro t m hm l hl he
    obtain ⟨z, hz, h⟩ := event_prod d _ l hl he
    rw [h, Commute.smul_left_iff₀ hz]
    exact (labels_commute_iff _ _ _ (hvalid t m hm)).mp (hcomm t m hm)
  · rintro ⟨hmem, hcomm, hprod⟩
    refine ⟨hmem, ?_,
      (event_prod_proportional_iff (fun e hm => hvalid _ _ (hmem e hm))
        D.nodup_toList D.toList_toFinset).mp (hprod D.toList D.nodup_toList D.toList_toFinset)⟩
    intro t m hm
    let E := D.filter (fun e => e.1 < t)
    obtain ⟨z, hz, he⟩ := event_prod d E E.toList E.nodup_toList E.toList_toFinset
    have hc := hcomm t m hm E.toList E.nodup_toList E.toList_toFinset
    rw [he, Commute.smul_left_iff₀ hz] at hc
    exact (labels_commute_iff _ _ _ (hvalid t m hm)).mpr hc

/-- For every square of side at least two, each round of the Bacon–Shor schedule is valid and
pairwise commuting. The schedule repeats every four rounds, and rounds zero and two differ.
Every valid check appears in each four-round window. Every qubit lies in the support of a
detector of weight at most twenty in each eight-round window. -/
theorem schedule_spec (d : ℕ) (hd : 2 ≤ d) :
    (∀ t e, e ∈ schedule d t → e.Valid d) ∧
    (∀ t e f, e ∈ schedule d t → f ∈ schedule d t → Commute (e.operator d) (f.operator d)) ∧
    (∀ t, schedule d (t + 4) = schedule d t) ∧ schedule d 0 ≠ schedule d 2 ∧
    (∀ e, e.Valid d → ∀ N, ∃ t, N ≤ t ∧ t < N + 4 ∧ e ∈ schedule d t) ∧
    (∀ N q, InSquare d q →
      ∃ D : Finset (ℕ × GridCheck), IsDetector d (schedule d) D ∧ detectorWeight D ≤ 20 ∧
        q ∈ detectorSupport D ∧ ∀ e ∈ D, N ≤ e.1 ∧ e.1 ≤ N + 7) := by
  refine ⟨schedule_valid d, ?_, schedule_periodic d, schedule_zero_ne_two d hd,
    fun e hv N => measured_every_period d e hv N, ?_⟩
  · intro t e f he hf
    rw [operator_eq_pauliXZ d e]
    exact (labels_commute_iff _ _ _ (schedule_valid d t f hf)).mp
      (schedule_commuting d t e f he hf)
  · intro N q hq
    obtain ⟨D, hD, hw, ht, hs⟩ := all_qubits_have_detectors d N (by omega) q hq
    exact ⟨D, (labelDetector_iff_isDetector (schedule_valid d) D).mp hD, hw, hs, ht⟩

end MathlibExt.Quantum.PauliXZ.BaconShor
