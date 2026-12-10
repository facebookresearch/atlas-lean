/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/MatrixRemoval.lean` (`openai/math`, lines 9–24 and 30–51 at
`3344da59991ed94f9ba711217b29c1d760badfa6`).
No copyright holder or per-file authors are stated in the source or license files.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in `lean/formalization.yaml` at the same commit).
-/

module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.Data.Nat.Find

/-!
# Ordered copies and edits of square binary matrices

An induced ordered copy matches every entry along independently increasing row and column maps.
The minimum edit count ranges over all matrices with no such copy, using Mathlib's Hamming
count on cell pairs, so both `false`-to-`true` and `true`-to-`false` edits are allowed.
-/

namespace OrderedBinaryMatrix

variable {k n : ℕ}

/-- The ordered copies of `H` in `A`, indexed by the two coordinate maps. -/
public noncomputable def orderedCopies (H : Matrix (Fin k) (Fin k) Bool)
    (A : Matrix (Fin n) (Fin n) Bool) : Finset ((Fin k → Fin n) × (Fin k → Fin n)) := by
  classical
  exact Finset.univ.filter fun rc ↦
    StrictMono rc.1 ∧ StrictMono rc.2 ∧ A.submatrix rc.1 rc.2 = H

/-- A pair of maps is an ordered copy exactly when both maps are strictly increasing and
all the selected entries agree with the pattern. -/
@[simp]
public theorem mem_orderedCopies {H : Matrix (Fin k) (Fin k) Bool}
    {A : Matrix (Fin n) (Fin n) Bool} {r c : Fin k → Fin n} :
    (r, c) ∈ orderedCopies H A ↔ StrictMono r ∧ StrictMono c ∧ A.submatrix r c = H := by
  classical
  simp [orderedCopies]

/-- `A` is `CopyFree H` if it contains no induced ordered copy of `H`. -/
public def CopyFree (H : Matrix (Fin k) (Fin k) Bool) (A : Matrix (Fin n) (Fin n) Bool) : Prop :=
  orderedCopies H A = ∅

/-- To show that a matrix is pattern-free, rule out every pair of increasing maps. -/
public theorem copyFree_iff {H : Matrix (Fin k) (Fin k) Bool}
    {A : Matrix (Fin n) (Fin n) Bool} :
    CopyFree H A ↔ ∀ r c : Fin k → Fin n, StrictMono r → StrictMono c → A.submatrix r c ≠ H := by
  simp [CopyFree, Finset.eq_empty_iff_forall_notMem]

private theorem exists_edit_count (hk : 0 < k) (H : Matrix (Fin k) (Fin k) Bool)
    (A : Matrix (Fin n) (Fin n) Bool) :
    ∃ m, ∃ B : Matrix (Fin n) (Fin n) Bool,
      CopyFree H B ∧ hammingDist (Function.uncurry A) (Function.uncurry B) = m := by
  let i : Fin k := ⟨0, hk⟩
  let B : Matrix (Fin n) (Fin n) Bool := Matrix.of fun _ _ ↦ Bool.not (H i i)
  refine ⟨_, B, copyFree_iff.mpr ?_, rfl⟩
  intro r c _ _ h
  have hbit : Bool.not (H i i) = H i i :=
    congrArg (fun M : Matrix (Fin k) (Fin k) Bool ↦ M i i) h
  cases e : H i i <;> simp [e] at hbit

/-- The least number of cells one must change to remove every ordered copy. For a nonempty
pattern there is always a pattern-free matrix: use a constant opposite to one of its entries. -/
public noncomputable def minEdits (hk : 0 < k) (H : Matrix (Fin k) (Fin k) Bool)
    (A : Matrix (Fin n) (Fin n) Bool) : ℕ := by
  classical
  exact Nat.find (exists_edit_count hk H A)

/-- Some pattern-free matrix attains the minimum edit count. -/
public theorem minEdits_attained (hk : 0 < k) (H : Matrix (Fin k) (Fin k) Bool)
    (A : Matrix (Fin n) (Fin n) Bool) :
    ∃ B : Matrix (Fin n) (Fin n) Bool,
      CopyFree H B ∧ hammingDist (Function.uncurry A) (Function.uncurry B) = minEdits hk H A := by
  classical
  exact Nat.find_spec (exists_edit_count hk H A)

/-- A natural lower bound on the minimum holds exactly when it holds for every pattern-free
matrix. -/
public theorem le_minEdits_iff {hk : 0 < k} {H : Matrix (Fin k) (Fin k) Bool}
    {A : Matrix (Fin n) (Fin n) Bool} {m : ℕ} :
    m ≤ minEdits hk H A ↔ ∀ B : Matrix (Fin n) (Fin n) Bool,
      CopyFree H B → m ≤ hammingDist (Function.uncurry A) (Function.uncurry B) := by
  classical
  constructor
  · intro hm B hB
    exact hm.trans (Nat.find_min' (exists_edit_count hk H A) ⟨B, hB, rfl⟩)
  · intro h
    obtain ⟨B, hB, hdist⟩ := minEdits_attained hk H A
    exact hdist ▸ h B hB

/-- The anchored `66 × 66` pattern used in the ordered binary matrix removal counterexample.
In the leading block the exceptional five columns record the binary digits of the offsets of the
last 32 rows (zero through 31), from most to least significant. Indices start at zero. -/
@[expose]
public def removalPattern : Matrix (Fin 66) (Fin 66) Bool := Matrix.of fun i j ↦
  let u := i.val
  let v := j.val
  if u < 64 then
    if v < 64 then
      if 32 ≤ u ∧ 59 ≤ v then
        decide (((u - 32) / (2 ^ (5 - (v - 58)))) % 2 = 1)
      else
        decide (u ≠ v)
    else
      decide ((u = 0 ∧ v = 64) ∨ (u = 1 ∧ v = 65))
  else if v < 64 then
    decide ((u = 64 ∧ v = 0) ∨ (u = 65 ∧ v = 1))
  else
    decide (u = 65 ∨ v = 64)

end OrderedBinaryMatrix
