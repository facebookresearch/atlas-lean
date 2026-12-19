/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/SensitivitySeparation.lean` (OpenAI, openai/math,
revision 3344da59991ed94f9ba711217b29c1d760badfa6), lines 10–28.
The source file supplies no separate copyright or individual author notice.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Powerset
public import MathlibExt.Analysis.Fourier.BooleanCube

/-!
# Sensitivity and block sensitivity on the Boolean cube

Sensitivity counts the single-coordinate changes detected by a Boolean function.
Block sensitivity allows disjoint nonempty sets of coordinates to change together.
Both global quantities take their maximum over the full cube.

## References

OpenAI, *A superquadratic separation between sensitivity and block sensitivity*,
September 25, 2026, §1, for the definitions. See also the
[pinned comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SensitivitySeparation.lean#L10-L28).
Here the block maximum is taken over the family of admissible finite collections.
-/

namespace BooleanCube

variable {n : ℕ}

/-- **Block flip.** Negate exactly the coordinates in `S` and leave all other
coordinates unchanged. -/
public def flipBlock (x : BoolCube n) (S : Finset (Fin n)) : BoolCube n :=
  fun i => if i ∈ S then !x i else x i

/-- **Block flip within the block.** A coordinate in the block is negated. -/
@[simp] public theorem flipBlock_apply_of_mem (x : BoolCube n) {S : Finset (Fin n)}
    {i : Fin n} (hi : i ∈ S) : flipBlock x S i = !x i := by
  simp [flipBlock, hi]

/-- **Block flip outside the block.** A coordinate outside the block is fixed. -/
@[simp] public theorem flipBlock_apply_of_notMem (x : BoolCube n) {S : Finset (Fin n)}
    {i : Fin n} (hi : i ∉ S) : flipBlock x S i = x i := by
  simp [flipBlock, hi]

/-- **Pointwise sensitivity.** The number of single-coordinate flips at `x`
that change the value of `f`. -/
public def sensitivityAt (f : BoolCube n → Bool) (x : BoolCube n) : ℕ :=
  (Finset.univ.filter fun i => f (flipBlock x {i}) ≠ f x).card

/-- **Sensitivity.** The maximum pointwise sensitivity over the entire cube. -/
public noncomputable def sensitivity (f : BoolCube n → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt f)

/-- **Pointwise block sensitivity.** The largest size of a pairwise disjoint
family of nonempty blocks each of whose flips at `x` changes the value of `f`. -/
public noncomputable def blockSensitivityAt (f : BoolCube n → Bool) (x : BoolCube n) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset (Finset (Fin n)))).filter fun S =>
    (∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B) ∧
      (∀ A ∈ S, A.Nonempty ∧ f (flipBlock x A) ≠ f x)).sup Finset.card

/-- **Block sensitivity.** The maximum pointwise block sensitivity over the entire cube. -/
public noncomputable def blockSensitivity (f : BoolCube n → Bool) : ℕ :=
  Finset.univ.sup (blockSensitivityAt f)

/-- **Count of sensitive coordinates.** Pointwise sensitivity is the cardinality
of the set of coordinates whose flip changes the function. -/
public theorem sensitivityAt_eq_card_filter (f : BoolCube n → Bool) (x : BoolCube n) :
    sensitivityAt f x = (Finset.univ.filter fun i => f (flipBlock x {i}) ≠ f x).card := by
  rw [sensitivityAt]

/-- **Pointwise sensitivity is bounded by sensitivity.** The global maximum
bounds the count at any input. -/
public theorem sensitivityAt_le_sensitivity (f : BoolCube n → Bool) (x : BoolCube n) :
    sensitivityAt f x ≤ sensitivity f := by
  unfold sensitivity
  exact Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x)

/-- **A sensitive block family gives a lower bound.** Any pairwise disjoint
family of nonempty sensitive blocks is counted in the pointwise maximum. -/
public theorem card_le_blockSensitivityAt (f : BoolCube n → Bool) (x : BoolCube n)
    (S : Finset (Finset (Fin n)))
    (hdisjoint : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B)
    (hsensitive : ∀ A ∈ S, A.Nonempty ∧ f (flipBlock x A) ≠ f x) :
    S.card ≤ blockSensitivityAt f x := by
  classical
  unfold blockSensitivityAt
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hdisjoint, hsensitive⟩)

/-- **Pointwise block sensitivity is bounded by block sensitivity.** The global
maximum bounds the block count at any input. -/
public theorem blockSensitivityAt_le_blockSensitivity (f : BoolCube n → Bool) (x : BoolCube n) :
    blockSensitivityAt f x ≤ blockSensitivity f := by
  unfold blockSensitivity
  exact Finset.le_sup (f := blockSensitivityAt f) (Finset.mem_univ x)

/-- **An upper bound for sensitivity.** A number bounds global sensitivity
exactly when it bounds pointwise sensitivity at every input. -/
public theorem sensitivity_le_iff (f : BoolCube n → Bool) (k : ℕ) :
    sensitivity f ≤ k ↔ ∀ x, sensitivityAt f x ≤ k := by
  unfold sensitivity
  simpa only [Finset.mem_univ, true_implies] using
    (Finset.sup_le_iff (s := Finset.univ) (f := sensitivityAt f) (a := k))

/-- **An upper bound for pointwise block sensitivity.** A number bounds the
maximum exactly when it bounds the size of every admissible family. -/
public theorem blockSensitivityAt_le_iff (f : BoolCube n → Bool) (x : BoolCube n) (k : ℕ) :
    blockSensitivityAt f x ≤ k ↔ ∀ S : Finset (Finset (Fin n)),
      (∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B) →
      (∀ A ∈ S, A.Nonempty ∧ f (flipBlock x A) ≠ f x) → S.card ≤ k := by
  classical
  unfold blockSensitivityAt
  rw [Finset.sup_le_iff]
  constructor
  · intro h S hd hs
    exact h S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hd, hs⟩)
  · intro h S hS
    obtain ⟨hd, hs⟩ := (Finset.mem_filter.mp hS).2
    exact h S hd hs

/-- **An upper bound for block sensitivity.** A number bounds global block
sensitivity exactly when it bounds the block sensitivity at every input. -/
public theorem blockSensitivity_le_iff (f : BoolCube n → Bool) (k : ℕ) :
    blockSensitivity f ≤ k ↔ ∀ x, blockSensitivityAt f x ≤ k := by
  unfold blockSensitivity
  simpa only [Finset.mem_univ, true_implies] using
    (Finset.sup_le_iff (s := Finset.univ) (f := blockSensitivityAt f) (a := k))

/-- **Sensitivity of a constant function.** No single-coordinate flip can
change a constant value. -/
@[simp] public theorem sensitivity_const (b : Bool) :
    sensitivity (fun _ : BoolCube n => b) = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold sensitivity
  apply Finset.sup_le
  intro x _
  simp [sensitivityAt]

/-- **Block sensitivity of a constant function.** Every admissible block family
for a constant function is empty. -/
@[simp] public theorem blockSensitivity_const (b : Bool) :
    blockSensitivity (fun _ : BoolCube n => b) = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  unfold blockSensitivity
  apply Finset.sup_le
  intro x _
  unfold blockSensitivityAt
  apply Finset.sup_le
  intro S hS
  have h := (Finset.mem_filter.mp hS).2.2
  have h0 : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun A hA => (h A hA).2 rfl
  simp [h0]

end BooleanCube
