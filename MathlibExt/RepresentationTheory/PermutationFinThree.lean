/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.CharacterInnerProduct
public import Mathlib.RepresentationTheory.Subrepresentation
public import Mathlib.RepresentationTheory.Irreducible

import Mathlib.Tactic.FieldSimp

/-!
# The real permutation representation on three coordinates

## i. Overview

The symmetric group `Equiv.Perm (Fin 3)` acts on real triples by
`ρ(g)v = v ∘ g.symm`. The coordinate mean splits this representation into
the trivial one-dimensional axis and the coordinate-sum-zero plane. The plane
has real dimension two and is irreducible. These are reusable representation
theory results, independent of any application.

## ii. Key results

* `axisStandardEquiv_equivariant`: an equivariant axis/plane splitting.
* `standardSpace_finrank`: the sum-zero plane has dimension two.
* `standardRepresentation_irreducible`: the sum-zero representation is irreducible.
* `axisRepresentation_irreducible`: the trivial real axis is irreducible.

## iii. Table of contents

* A. The permutation representation, coordinate sum and invariant plane.
* B. The axis/plane equivalence and its equivariance.
* C. Coordinates of the standard plane.
* D. Generating reflections and nonzero invariant subspaces.
* E. Irreducibility of the plane and the trivial axis.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.RepresentationTheory.PermutationFinThree

open scoped Matrix

/-- The real representation of `Equiv.Perm (Fin 3)` on triples given by
`ρ(g)v = v ∘ g.symm`. -/
def permutationRepresentation : Representation ℝ (Equiv.Perm (Fin 3)) (Fin 3 → ℝ) where
  toFun g :=
    { toFun v := v ∘ g.symm
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by ext v i; rfl
  map_mul' g h := by ext v i; rfl

/-- Every permutation acts on real triples by the inverse coordinate permutation. -/
lemma permutationRepresentation_apply (g : Equiv.Perm (Fin 3)) (v : Fin 3 → ℝ) :
    permutationRepresentation g v = v ∘ g.symm := rfl

/-! ## A. Coordinate sum and the invariant standard plane -/

/-- The real linear functional `v ↦ v₀ + v₁ + v₂` on real triples. -/
def coordinateSum : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun v := v 0 + v 1 + v 2
  map_add' v w := by simp only [Pi.add_apply]; ring
  map_smul' c v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The coordinate mean `(v₀ + v₁ + v₂)/3` as a real linear functional. -/
def coordinateMean : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := (1 / 3 : ℝ) • coordinateSum

/-- Every coordinate permutation preserves the sum of a real triple's coordinates. -/
lemma coordinateSum_invariant (g : Equiv.Perm (Fin 3)) (v : Fin 3 → ℝ) :
    coordinateSum (permutationRepresentation g v) = coordinateSum v := by
  rw [permutationRepresentation_apply]
  change v (g.symm 0) + v (g.symm 1) + v (g.symm 2) = v 0 + v 1 + v 2
  simpa only [Fin.sum_univ_three] using Equiv.sum_comp g.symm v

/-- Every coordinate permutation preserves the coordinate mean. -/
lemma coordinateMean_invariant (g : Equiv.Perm (Fin 3)) (v : Fin 3 → ℝ) :
    coordinateMean (permutationRepresentation g v) = coordinateMean v := by
  change (1 / 3 : ℝ) * coordinateSum (permutationRepresentation g v) =
    (1 / 3 : ℝ) * coordinateSum v
  rw [coordinateSum_invariant]

/-- The invariant real plane of real triples satisfying `v₀ + v₁ + v₂ = 0`. -/
def standardSubrepresentation : Subrepresentation permutationRepresentation where
  toSubmodule := LinearMap.ker coordinateSum
  apply_mem_toSubmodule g v hv := by
    change coordinateSum (permutationRepresentation g v) = 0
    rw [coordinateSum_invariant]
    exact hv

/-- The coordinate-sum-zero plane for the permutation action. -/
abbrev StandardSpace := standardSubrepresentation.toSubmodule

/-- The restriction of the permutation action to the coordinate-sum-zero plane. -/
def standardRepresentation : Representation ℝ (Equiv.Perm (Fin 3)) StandardSpace :=
  standardSubrepresentation.toRepresentation

/-- Adding a constant axis vector to a sum-zero vector has that constant coordinate mean. -/
lemma coordinateMean_axis_add (c : ℝ) (v : StandardSpace) :
    coordinateMean (fun k => c + v.val k) = c := by
  have hv : v.val 0 + v.val 1 + v.val 2 = 0 := v.property
  change (1 / 3 : ℝ) * ((c + v.val 0) + (c + v.val 1) + (c + v.val 2)) = c
  linarith

/-! ## B. The coordinate axis/plane equivalence and its equivariance -/

/-- The equivalence `v ↦ (mean(v), v - mean(v)·(1,1,1))`, with inverse
`(c,w) ↦ c·(1,1,1) + w`, from real triples to an axis coordinate and a sum-zero vector. -/
def axisStandardEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] (ℝ × StandardSpace) where
  toFun v := (coordinateMean v, ⟨fun k => v k - coordinateMean v, by
    change (v 0 - coordinateMean v) + (v 1 - coordinateMean v) +
      (v 2 - coordinateMean v) = 0
    dsimp [coordinateMean, coordinateSum]
    ring⟩)
  invFun v := fun k => v.1 + v.2.val k
  left_inv v := by
    funext k
    change coordinateMean v + (v k - coordinateMean v) = v k
    ring
  right_inv v := by
    apply Prod.ext
    · exact coordinateMean_axis_add v.1 v.2
    · apply Subtype.ext
      funext k
      change v.1 + v.2.val k - coordinateMean (fun j => v.1 + v.2.val j) = v.2.val k
      rw [coordinateMean_axis_add]
      ring
  map_add' v w := by
    apply Prod.ext
    · exact coordinateMean.map_add v w
    · apply Subtype.ext
      funext k
      change v k + w k - coordinateMean (v + w) =
        (v k - coordinateMean v) + (w k - coordinateMean w)
      rw [map_add]
      ring
  map_smul' c v := by
    apply Prod.ext
    · exact coordinateMean.map_smul c v
    · apply Subtype.ext
      funext k
      change c * v k - coordinateMean (c • v) = c * (v k - coordinateMean v)
      simp only [map_smul, smul_eq_mul]
      ring

/-- For every coordinate permutation `g` and real triple `v`, the axis/plane
equivalence intertwines the permutation action with the product of the trivial real
axis representation and the restriction to the coordinate-sum-zero plane. -/
lemma axisStandardEquiv_equivariant (g : Equiv.Perm (Fin 3)) (v : Fin 3 → ℝ) :
    axisStandardEquiv (permutationRepresentation g v) =
      ((Representation.trivial ℝ (Equiv.Perm (Fin 3)) ℝ).prod standardRepresentation) g
        (axisStandardEquiv v) := by
  apply Prod.ext
  · exact coordinateMean_invariant g v
  · apply Subtype.ext
    funext k
    change permutationRepresentation g v k - coordinateMean (permutationRepresentation g v) =
      permutationRepresentation g (fun j => v j - coordinateMean v) k
    rw [coordinateMean_invariant]
    simp only [permutationRepresentation_apply, Function.comp_apply]

/-! ## C. Coordinates of the standard plane -/

/-- Sum-zero triples have coordinates `(v₀,v₁)`, with inverse `(x,y) ↦ (x,y,-x-y)`. -/
def standardCoordinatesEquiv : StandardSpace ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v := ![v.val 0, v.val 1]
  invFun v := ⟨![v 0, v 1, -v 0 - v 1], by
    change v 0 + v 1 + (-v 0 - v 1) = 0
    ring⟩
  left_inv v := by
    apply Subtype.ext
    funext k
    have hv : v.val 0 + v.val 1 + v.val 2 = 0 := v.property
    fin_cases k
    · rfl
    · rfl
    · change -v.val 0 - v.val 1 = v.val 2
      linarith
  right_inv v := by ext k; fin_cases k <;> rfl
  map_add' v w := by ext k; fin_cases k <;> rfl
  map_smul' c v := by ext k; fin_cases k <;> rfl

/-- The real coordinate-sum-zero plane has dimension two. -/
lemma standardSpace_finrank : Module.finrank ℝ StandardSpace = 2 := by
  calc
    Module.finrank ℝ StandardSpace = Module.finrank ℝ (Fin 2 → ℝ) :=
      standardCoordinatesEquiv.finrank_eq
    _ = 2 := by simp

/-! ## D. Concrete standard-plane coordinates and generating reflections -/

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
  · change permutationRepresentation (Equiv.swap (0 : Fin 3) 1) v.val 0 = v.val 1
    simp [permutationRepresentation_apply]
  · change permutationRepresentation (Equiv.swap (0 : Fin 3) 1) v.val 1 = v.val 0
    simp [permutationRepresentation_apply]

/-- Reflection exchanging coordinates one and two sends `(x,y)` to `(x,-x-y)`. -/
lemma standardCoordinates_swap12 (v : StandardSpace) :
    standardCoordinatesEquiv (standardRepresentation (Equiv.swap (1 : Fin 3) 2) v) =
      ![v.val 0, -v.val 0 - v.val 1] := by
  ext k
  fin_cases k
  · change permutationRepresentation (Equiv.swap (1 : Fin 3) 2) v.val 0 = v.val 0
    simp [permutationRepresentation_apply, Equiv.swap_apply_def]
  · change permutationRepresentation (Equiv.swap (1 : Fin 3) 2) v.val 1 =
      -v.val 0 - v.val 1
    have hv : v.val 0 + v.val 1 + v.val 2 = 0 := v.property
    have he : v.val 2 = -v.val 0 - v.val 1 := by linarith
    simpa [permutationRepresentation_apply, Equiv.swap_apply_def] using he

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

/-! ## E. Nonzero invariant subspaces and irreducibility -/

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

/-- For the real permutation representation of `Equiv.Perm (Fin 3)`, the subspace
`v₀ + v₁ + v₂ = 0` is irreducible: it is nontrivial and has no invariant subspaces
other than zero and the whole plane. -/
lemma standardRepresentation_irreducible : standardRepresentation.IsIrreducible := by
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


/-- The trivial one-dimensional real representation of `Equiv.Perm (Fin 3)`
is irreducible. -/
lemma axisRepresentation_irreducible :
    (Representation.trivial ℝ (Equiv.Perm (Fin 3)) ℝ).IsIrreducible :=
  CharacterTheory.isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℝ)

end MathlibExt.RepresentationTheory.PermutationFinThree
