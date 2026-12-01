/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.Homological.ContCohomology.H1Iso

/-!
# Degree-one continuous cohomology with trivial action

Let `X` be a topological representation of a topological group `G` on which `G` acts trivially.
Then the continuous inhomogeneous `1`-cocycles of `X` are the continuous homomorphisms
`G → X`, the `1`-coboundaries vanish, and `continuousCohomology 1 X` is isomorphic, as an
additive group, to the continuous homomorphisms `Additive G →ₜ+ X`
(`ContinuousCohomology.H1IsoOfIsTrivial`). The class of a homogeneous `1`-cocycle `z` goes to
`g ↦ z 1 g` (`ContinuousCohomology.H1IsoOfIsTrivial_π_apply_apply`).

This is the continuous analogue of Mathlib's `groupCohomology.H1IsoOfIsTrivial`. Mathlib has no
`k`-module structure on `Additive G →ₜ+ X`, so the isomorphism is one of additive groups; its
`k`-linear counterpart is `ContinuousCohomology.h1Equiv` composed with the identification of the
cocycles.
-/

@[expose] public section

namespace ContinuousCohomology

open CategoryTheory TopRep ContRepresentation

variable {k G : Type*} [Ring k] [Group G] [TopologicalSpace k] [TopologicalSpace G]
  [IsTopologicalGroup G]
variable (X : TopRep k G) [X.ρ.toRepresentation.IsTrivial]

-- With trivial action, `g • x = x`.
omit [IsTopologicalGroup G] [TopologicalSpace G] in
lemma ρ_apply_of_isTrivial (g : G) (x : X) : X.ρ g x = x :=
  Representation.isTrivial_apply X.ρ.toRepresentation g x

-- With trivial action, the action map `G × X → X` is jointly continuous.
omit [IsTopologicalGroup G] in
lemma continuous_ρ_of_isTrivial : Continuous fun p : G × X ↦ X.ρ p.1 p.2 := by
  simp only [ρ_apply_of_isTrivial]
  exact continuous_snd

-- With trivial action, there are no nonzero `1`-coboundaries.
omit [IsTopologicalGroup G] in
lemma oneCoboundaries_eq_bot_of_isTrivial : oneCoboundaries X = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f ⟨m, hm⟩ => ?_
  ext g
  simp [hm g, ρ_apply_of_isTrivial]

-- With trivial action, the `1`-cocycles are the continuous homomorphisms `Additive G →ₜ+ X`.
omit [IsTopologicalGroup G] in
def oneCocyclesIsoOfIsTrivial : oneCocycles X ≃+ (Additive G →ₜ+ X) where
  toFun f :=
    { toFun := fun g => (f : C(G, X)) (Additive.toMul g)
      map_zero' := by
        have h := f.2 1 1
        simp only [mul_one, ρ_apply_of_isTrivial] at h
        simpa using h
      map_add' := fun g h => by
        have := f.2 (Additive.toMul g) (Additive.toMul h)
        simpa [ρ_apply_of_isTrivial] using this
      continuous_toFun := (f : C(G, X)).continuous.comp continuous_toMul }
  invFun φ := ⟨⟨fun g => φ (Additive.ofMul g), φ.continuous.comp continuous_ofMul⟩,
    fun g h => by simp [ρ_apply_of_isTrivial]⟩
  left_inv f := rfl
  right_inv φ := rfl
  map_add' _ _ := rfl

omit [IsTopologicalGroup G] in
@[simp]
lemma oneCocyclesIsoOfIsTrivial_apply (f : oneCocycles X) (g : G) :
    oneCocyclesIsoOfIsTrivial X f (Additive.ofMul g) = (f : C(G, X)) g := rfl

/-- **Degree-one continuous cohomology with trivial action.** If a topological group `G` acts
trivially on the topological representation `X`, then `continuousCohomology 1 X` is isomorphic,
as an additive group, to the group `Additive G →ₜ+ X` of continuous homomorphisms `G → X`: the
continuous `1`-cocycles are the continuous homomorphisms and the `1`-coboundaries vanish.

This is the continuous analogue of Mathlib's `groupCohomology.H1IsoOfIsTrivial`. -/
noncomputable def H1IsoOfIsTrivial : continuousCohomology 1 X ≃+ (Additive G →ₜ+ X) :=
  (h1Equiv (continuous_ρ_of_isTrivial X)).toAddEquiv.trans <|
    (Submodule.quotEquivOfEqBot _ (by
      rw [oneCoboundaries_eq_bot_of_isTrivial, Submodule.comap_bot,
        Submodule.ker_subtype])).toAddEquiv.trans
      (oneCocyclesIsoOfIsTrivial X)

-- `H1IsoOfIsTrivial` sends the class of a homogeneous `1`-cocycle `z` to the continuous
-- homomorphism `g ↦ z 1 g`.
theorem H1IsoOfIsTrivial_π_apply_apply (z : cocycles X 1) (g : G) :
    H1IsoOfIsTrivial X ((π X 1).hom z) (Additive.ofMul g) =
      (((homogeneousCochains X).iCycles 1).hom z).1 1 g := by
  simp only [H1IsoOfIsTrivial, AddEquiv.trans_apply, LinearEquiv.coe_toAddEquiv]
  have h := h1Equiv_π_apply (continuous_ρ_of_isTrivial X) z
  erw [h]
  rfl

end ContinuousCohomology
