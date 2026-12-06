/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import MathlibExt.CategoryTheory.Action.DiscreteAbelian

/-!
# Nontrivial discrete actions, inverse restriction and additive comparisons

The cyclic group of order three translates an integer vector with coordinates
`(3,5,7)`. Restriction along group inversion changes the generator's zeroth
coordinate from five to seven. Equivariant negation is bundled, recovered through
the hom equivalence, and inverted by the bijective-map isomorphism. The restriction
composition and equal-map components retain the original vector.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace DiscreteAbelianNontrivialRestrictionClients

private abbrev G := Multiplicative (ZMod 3)
private abbrev M := ZMod 3 → ℤ
private instance : TopologicalSpace G := ⊥
private instance : DiscreteTopology G := ⟨rfl⟩
private instance : TopologicalSpace M := ⊥
private instance : DiscreteTopology M := ⟨rfl⟩
private instance : DistribMulAction G M where
  smul g f i := f (i + g.toAdd)
  one_smul f := by
    funext i
    change f (i + 0) = f i
    rw [add_zero]
  mul_smul g h f := by
    funext i
    change f (i + (g.toAdd + h.toAdd)) = f ((i + g.toAdd) + h.toAdd)
    rw [add_assoc]
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
private instance : ContinuousSMul G M := ⟨continuous_of_discreteTopology⟩

private abbrev X := DiscreteAbelianAction.of G M
private def generator : G := Multiplicative.ofAdd 1
private def v (i : ZMod 3) : ℤ := if i = 0 then 3 else if i = 1 then 5 else 7
private def φ : G →ₜ* G where
  toMonoidHom := invMonoidHom
  continuous_toFun := continuous_of_discreteTopology

private def rawNeg :
    DiscreteAbelianAction.underlying X →+[G] DiscreteAbelianAction.underlying X :=
  { __ := -AddMonoidHom.id M
    map_smul' := by
      intro g f
      funext i
      rfl }
private def f : X ⟶ X := DiscreteAbelianAction.ofAddHom rawNeg

private theorem f_bijective : Function.Bijective (DiscreteAbelianAction.homToAdd f) := by
  constructor
  · intro x y h
    change -x = -y at h
    simpa only [neg_neg] using congrArg Neg.neg h
  · intro y
    refine ⟨-y, ?_⟩
    change -(-y) = y
    exact neg_neg y

private def e : X ≅ X := DiscreteAbelianAction.isoOfBijective f f_bijective

private theorem inverse_vector : (DiscreteAbelianAction.homToAdd e.inv v : M) = -v := by
  have h := congrArg (fun k : X ⟶ X => DiscreteAbelianAction.homToAdd k v) e.inv_hom_id
  change (-(DiscreteAbelianAction.homToAdd e.inv v) : M) = v at h
  funext i
  change DiscreteAbelianAction.homToAdd e.inv v i = -(v i)
  have hi := congrFun h i
  change -(DiscreteAbelianAction.homToAdd e.inv v i) = v i at hi
  simpa only [neg_neg] using congrArg (fun x : ℤ => -x) hi

example : (X.obj.obj.ρ generator).asHom.hom v 0 = (5 : ℤ) := by
  rfl

example : (((DiscreteAbelianAction.res φ).obj X).obj.obj.ρ generator).asHom.hom v 0 =
    (7 : ℤ) := by
  rfl

example : (DiscreteAbelianAction.homEquiv X X f).1 v 0 = -(3 : ℤ) := by
  rfl

example : DiscreteAbelianAction.homToAdd
    ((DiscreteAbelianAction.homEquiv X X).symm rawNeg) v 0 = -(3 : ℤ) := by
  rfl

example : DiscreteAbelianAction.homToAdd e.inv v 0 = -(3 : ℤ) := by
  rw [inverse_vector]
  rfl

example : DiscreteAbelianAction.homToAdd
    ((DiscreteAbelianAction.resComp φ φ).hom.app X) v 0 = (3 : ℤ) := by
  rfl

example : DiscreteAbelianAction.homToAdd
    ((DiscreteAbelianAction.resCongr φ φ rfl).hom.app X) v 0 = (3 : ℤ) := by
  rfl

example : (DiscreteAbelianAction.homEquiv X X f).toAddMonoidHom v 1 = -(5 : ℤ) := by
  rfl

example : rawNeg.toAddMonoidHom (generator • v) 0 = -(5 : ℤ) := by
  calc
    rawNeg.toAddMonoidHom (generator • v) 0 = (generator • rawNeg v) 0 :=
      congrFun (rawNeg.map_smul' generator v) 0
    _ = -(5 : ℤ) := rfl

example : DiscreteAbelianAction.homToAdd (DiscreteAbelianAction.ofUnderlyingIso X).hom v =
    v := by
  rfl

example : DiscreteAbelianAction.homToAdd (DiscreteAbelianAction.ofUnderlyingIso X).inv v =
    v := by
  rfl

end DiscreteAbelianNontrivialRestrictionClients
