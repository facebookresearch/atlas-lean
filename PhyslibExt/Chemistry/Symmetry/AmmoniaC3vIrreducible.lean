/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Chemistry.Symmetry.AmmoniaC3vSplit
public import Mathlib.RepresentationTheory.Irreducible

import Mathlib.Tactic.FieldSimp

/-!
# Irreducible axis and standard representations of ammonia C3v

## i. Overview

The specified ammonia geometry realizes C3v as permutations of three Cartesian
coordinates. Its fixed axis is the trivial representation A1, and the plane of
coordinate sum zero is the two-dimensional representation E. This module proves
irreducibility of both representations. Combined with the actual internal-mode
quotient equivalence in `AmmoniaC3vSplit`, this gives two A1 and two E copies.

## ii. Key results

* `axisRepresentation_irreducible`: the real one-dimensional fixed axis is irreducible.
* `standardRepresentation_irreducible`: the real sum-zero plane is irreducible.

## iii. Table of contents

* A. Concrete standard-plane coordinates and generating reflections.
* B. Nonzero invariant subspaces and irreducibility.
* C. The trivial fixed-axis representation.

## iv. References

[Purdue University, *Vibrational Modes of Ammonia*][purdue-ammonia-vibrations]
illustrates the two A1 modes and
two doubly degenerate E pairs. The invariant-subspace proofs below are derived for
the exact coordinate-permutation model; no character-table decomposition is assumed.
-/

@[expose] public section

noncomputable section

namespace Chemistry.Symmetry.AmmoniaC3v

open scoped Matrix

/-! ## A. Concrete standard-plane coordinates and generating reflections -/

/-- The sum-zero Cartesian vector `(x,y,-x-y)`. -/
def standardVector (x y : ℝ) : StandardSpace := standardCoordinatesEquiv.symm ![x, y]

/-- The two coordinates of `(x,y,-x-y)` are `(x,y)`. -/
lemma standardVector_coordinates (x y : ℝ) :
    standardCoordinatesEquiv (standardVector x y) = ![x, y] :=
  standardCoordinatesEquiv.apply_symm_apply _

/-- The vector with both independent coordinates zero is zero. -/
lemma standardVector_zero : standardVector 0 0 = 0 := by
  apply standardCoordinatesEquiv.injective
  rw [standardVector_coordinates, map_zero]
  ext k
  fin_cases k <;> rfl

/-- Reflection exchanging coordinates zero and one swaps the two plane coordinates. -/
lemma standardCoordinates_swap01 (v : StandardSpace) :
    standardCoordinatesEquiv (standardRepresentation (Equiv.swap (0 : Fin 3) 1) v) =
      ![v.val 1, v.val 0] := by
  ext k
  fin_cases k
  · change cartesianRepresentation (Equiv.swap (0 : Fin 3) 1) v.val 0 = v.val 1
    simp [cartesianRepresentation_apply]
  · change cartesianRepresentation (Equiv.swap (0 : Fin 3) 1) v.val 1 = v.val 0
    simp [cartesianRepresentation_apply]

/-- Reflection exchanging coordinates one and two sends `(x,y)` to `(x,-x-y)`. -/
lemma standardCoordinates_swap12 (v : StandardSpace) :
    standardCoordinatesEquiv (standardRepresentation (Equiv.swap (1 : Fin 3) 2) v) =
      ![v.val 0, -v.val 0 - v.val 1] := by
  ext k
  fin_cases k
  · change cartesianRepresentation (Equiv.swap (1 : Fin 3) 2) v.val 0 = v.val 0
    simp [cartesianRepresentation_apply, Equiv.swap_apply_def]
  · change cartesianRepresentation (Equiv.swap (1 : Fin 3) 2) v.val 1 =
      -v.val 0 - v.val 1
    have hv : v.val 0 + v.val 1 + v.val 2 = 0 := v.property
    have he : v.val 2 = -v.val 0 - v.val 1 := by linarith
    simpa [cartesianRepresentation_apply, Equiv.swap_apply_def] using he

/-- The zero/one reflection exchanges `(x,y,-x-y)` with `(y,x,-x-y)`. -/
lemma standardVector_swap01 (x y : ℝ) :
    standardRepresentation (Equiv.swap (0 : Fin 3) 1) (standardVector x y) =
      standardVector y x := by
  apply standardCoordinatesEquiv.injective
  rw [standardCoordinates_swap01, standardVector_coordinates]
  rfl

/-- The one/two reflection sends `(x,y,-x-y)` to `(x,-x-y,y)`. -/
lemma standardVector_swap12 (x y : ℝ) :
    standardRepresentation (Equiv.swap (1 : Fin 3) 2) (standardVector x y) =
      standardVector x (-x - y) := by
  apply standardCoordinatesEquiv.injective
  rw [standardCoordinates_swap12, standardVector_coordinates]
  rfl

/-! ## B. Nonzero invariant subspaces and irreducibility -/

/-- Every nonzero subrepresentation of the real sum-zero plane contains the coordinate
basis vectors `(1,0,-1)` and `(0,1,-1)`. -/
lemma standardSubrepresentation_basis (p : Subrepresentation standardRepresentation)
    (v : StandardSpace) (hv : v ∈ p) (hv0 : v ≠ 0) :
    standardVector 1 0 ∈ p ∧ standardVector 0 1 ∈ p := by
  let x := v.val 0
  let y := v.val 1
  have hvxy : v = standardVector x y := by
    apply standardCoordinatesEquiv.injective
    exact (standardVector_coordinates x y).symm
  have hvmem : standardVector x y ∈ p := hvxy ▸ hv
  by_cases hxy : x = y
  · have hx : x ≠ 0 := by
      intro hx
      have hy : y = 0 := hxy.symm.trans hx
      apply hv0
      rw [hvxy, hx, hy, standardVector_zero]
    have hxx : standardVector x x ∈ p := by simpa only [hxy.symm] using hvmem
    have ht := p.apply_mem_toSubmodule (Equiv.swap (1 : Fin 3) 2) hxx
    rw [standardVector_swap12] at ht
    have hs := p.toSubmodule.smul_mem (1 / (3 * x)) (p.toSubmodule.sub_mem hxx ht)
    have he : (1 / (3 * x)) • (standardVector x x - standardVector x (-x - x)) =
        standardVector 0 1 := by
      apply standardCoordinatesEquiv.injective
      rw [map_smul, map_sub, standardVector_coordinates, standardVector_coordinates,
        standardVector_coordinates]
      ext k
      fin_cases k
      · change (1 / (3 * x)) * (x - x) = 0
        simp
      · change (1 / (3 * x)) * (x - (-x - x)) = 1
        field_simp [hx]
        ring
    have h01 : standardVector 0 1 ∈ p := he ▸ hs
    have h10 := p.apply_mem_toSubmodule (Equiv.swap (0 : Fin 3) 1) h01
    refine ⟨?_, h01⟩
    change standardVector 1 0 ∈ p.toSubmodule
    simpa only [standardVector_swap01] using h10
  · have hs := p.apply_mem_toSubmodule (Equiv.swap (0 : Fin 3) 1) hvmem
    rw [standardVector_swap01] at hs
    have hd := p.toSubmodule.smul_mem (1 / (x - y)) (p.toSubmodule.sub_mem hvmem hs)
    have he : (1 / (x - y)) • (standardVector x y - standardVector y x) =
        standardVector 1 (-1) := by
      apply standardCoordinatesEquiv.injective
      rw [map_smul, map_sub, standardVector_coordinates, standardVector_coordinates,
        standardVector_coordinates]
      ext k
      fin_cases k
      · change (1 / (x - y)) * (x - y) = 1
        field_simp [sub_ne_zero.mpr hxy]
      · change (1 / (x - y)) * (y - x) = -1
        field_simp [sub_ne_zero.mpr hxy]
        ring
    have hw : standardVector 1 (-1) ∈ p := he ▸ hd
    have ht := p.apply_mem_toSubmodule (Equiv.swap (1 : Fin 3) 2) hw
    have h10 : standardVector 1 0 ∈ p := by
      change standardVector 1 0 ∈ p.toSubmodule
      simpa only [standardVector_swap12, sub_self] using ht
    have h01 := p.apply_mem_toSubmodule (Equiv.swap (0 : Fin 3) 1) h10
    refine ⟨h10, ?_⟩
    change standardVector 0 1 ∈ p.toSubmodule
    simpa only [standardVector_swap01] using h01

/-- For the coordinate-permutation realization of C3v, the real plane
`v₀ + v₁ + v₂ = 0` is irreducible: it is nontrivial and its only invariant
subspaces are zero and the whole plane. Together with its proved dimension two,
this is the E representation in the ammonia internal-mode decomposition.

Source: [Purdue University, *Vibrational Modes of Ammonia*][purdue-ammonia-vibrations]
illustrates the E labels. The invariant-subspace proof for this exact Cartesian
coordinate-permutation model is derived here. -/
theorem standardRepresentation_irreducible : standardRepresentation.IsIrreducible := by
  classical
  have hbt : (⊥ : Subrepresentation standardRepresentation) ≠ ⊤ := by
    intro h
    have hm : standardVector 1 0 ∈ (⊥ : Subrepresentation standardRepresentation) := by
      rw [h]
      trivial
    change standardVector 1 0 ∈ (⊥ : Submodule ℝ StandardSpace) at hm
    have hz : standardVector 1 0 = 0 := by
      simpa only [Submodule.mem_bot] using hm
    have hc := congrArg (fun w : StandardSpace => w.val 0) hz
    change (1 : ℝ) = 0 at hc
    norm_num at hc
  refine { exists_pair_ne := ⟨⊥, ⊤, hbt⟩, eq_bot_or_eq_top := ?_ }
  intro p
  by_cases hp : p = ⊥
  · exact Or.inl hp
  right
  have hex : ∃ v : StandardSpace, v ∈ p ∧ v ≠ 0 := by
    by_contra hn
    apply hp
    apply Subrepresentation.toSubmodule_injective
    apply le_antisymm
    · intro v hv
      change v = 0
      by_contra hv0
      exact hn ⟨v, hv, hv0⟩
    · exact bot_le
  obtain ⟨v, hv, hv0⟩ := hex
  obtain ⟨h10, h01⟩ := standardSubrepresentation_basis p v hv hv0
  apply Subrepresentation.toSubmodule_injective
  apply top_unique
  intro w _
  have hw : w = w.val 0 • standardVector 1 0 + w.val 1 • standardVector 0 1 := by
    apply standardCoordinatesEquiv.injective
    rw [map_add, map_smul, map_smul, standardVector_coordinates, standardVector_coordinates]
    ext k
    fin_cases k
    · change w.val 0 = w.val 0 * 1 + w.val 1 * 0
      ring
    · change w.val 1 = w.val 0 * 0 + w.val 1 * 1
      ring
  rw [hw]
  exact p.toSubmodule.add_mem (p.toSubmodule.smul_mem _ h10) (p.toSubmodule.smul_mem _ h01)

/-! ## C. The trivial fixed-axis representation -/

/-- The trivial real one-dimensional representation of the coordinate-permutation
group C3v is irreducible. This is the fixed-axis representation A1.

Source: [Purdue University, *Vibrational Modes of Ammonia*][purdue-ammonia-vibrations]
illustrates the A1 labels. Irreducibility follows here from simplicity of the real
one-dimensional module. -/
theorem axisRepresentation_irreducible :
    (Representation.trivial ℝ (Equiv.Perm (Fin 3)) ℝ).IsIrreducible := by
  let e : Subrepresentation (Representation.trivial ℝ (Equiv.Perm (Fin 3)) ℝ) ≃o
      Submodule ℝ ℝ :=
    { toFun := Subrepresentation.toSubmodule
      invFun N :=
        { toSubmodule := N
          apply_mem_toSubmodule g v hv := by
            simpa only [Representation.trivial_apply] using hv }
      left_inv p := Subrepresentation.toSubmodule_injective rfl
      right_inv N := rfl
      map_rel_iff' := by rfl }
  have h : IsSimpleOrder (Submodule ℝ ℝ) := by
    rw [← isSimpleModule_iff]
    infer_instance
  exact e.isSimpleOrder_iff.mpr h

end Chemistry.Symmetry.AmmoniaC3v
