/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Induced conjugation on subgroup cohomology with trivial coefficients

The action map is native group-cohomology functoriality: conjugate the subgroup
argument by g⁻¹(-)g and act on coefficients by ρ(g). For a commutative ambient
group and trivial coefficients, this actual cochain map is the identity in
every degree. The resulting action descends to the quotient by the subgroup
and is proved trivial before any comparison with derived invariants.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace groupCohomology

variable {k G : Type u} [CommRing k] [CommGroup G]
variable (M : Rep.{u} k G) (N : Subgroup G) [N.Normal]

/-- The actual inverse-conjugation automorphism on the normal subgroup. -/
def subgroupConjugation (g : G) : N →* N where
  toFun n := ⟨g⁻¹ * n.val * g, Subgroup.Normal.conj_mem' inferInstance n.val n.property g⟩
  map_one' := by ext; simp
  map_mul' a b := by
    apply Subtype.ext
    change g⁻¹ * (a.val * b.val) * g = (g⁻¹ * a.val * g) * (g⁻¹ * b.val * g)
    simp only [mul_assoc, mul_inv_cancel_left]

/-- The actual coefficient action intertwines the conjugated subgroup action. -/
def subgroupConjugationCoefficient (g : G) :
    Rep.res (subgroupConjugation N g) (Rep.res N.subtype M) ⟶ Rep.res N.subtype M :=
  Rep.ofHom ⟨M.ρ g, fun n => by
    change (M.ρ g) * M.ρ (g⁻¹ * n.val * g) = M.ρ n.val * M.ρ g
    rw [← M.ρ.map_mul, ← M.ρ.map_mul]
    congr 1
    simp only [mul_assoc, mul_inv_cancel_left]⟩

/-- The subgroup-conjugation cochain map is the existing native map. -/
def subgroupConjugationCochainMap (g : G) :
    inhomogeneousCochains (Rep.res N.subtype M) ⟶
      inhomogeneousCochains (Rep.res N.subtype M) :=
  cochainsMap (subgroupConjugation N g) (subgroupConjugationCoefficient M N g)

section Commutative

variable [M.IsTrivial]

/-- In a commutative group the actual conjugation homomorphism is the identity. -/
lemma subgroupConjugation_eq_id (g : G) : subgroupConjugation N g = MonoidHom.id N := by
  ext n
  change g⁻¹ * n.val * g = n.val
  exact (mul_right_comm g⁻¹ n.val g).trans (by rw [inv_mul_cancel, one_mul])

/-- Triviality is checked on native cochain coordinates, not postulated on H1. -/
lemma subgroupConjugationCochainMap_eq_id (g : G) :
    subgroupConjugationCochainMap M N g =
      𝟙 (inhomogeneousCochains (Rep.res N.subtype M)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  funext x
  change M.ρ g (f (subgroupConjugation N g ∘ x)) = f x
  rw [Representation.isTrivial_apply]
  congr 1
  funext i
  exact congrArg (fun h : N →* N => h (x i)) (subgroupConjugation_eq_id N g)

/-- Native group-cohomology maps retain the same computed conjugation action. -/
def subgroupConjugationMap (g : G) (n : ℕ) :
    groupCohomology (Rep.res N.subtype M) n ⟶
      groupCohomology (Rep.res N.subtype M) n :=
  map (subgroupConjugation N g) (subgroupConjugationCoefficient M N g) n

@[simp]
lemma subgroupConjugationMap_eq_id (g : G) (n : ℕ) :
    subgroupConjugationMap M N g n = 𝟙 _ := by
  change HomologicalComplex.homologyMap (subgroupConjugationCochainMap M N g) n =
    𝟙 ((inhomogeneousCochains (Rep.res N.subtype M)).homology n)
  rw [subgroupConjugationCochainMap_eq_id, HomologicalComplex.homologyMap_id]

/-- The H1 action uses those actual native maps, with multiplication proved from them. -/
def subgroupH1ConjugationRepresentation : Representation k G
    (groupCohomology (Rep.res N.subtype M) 1) where
  toFun g := (subgroupConjugationMap M N g 1).hom
  map_one' := by rw [subgroupConjugationMap_eq_id]; rfl
  map_mul' g h := by rw [subgroupConjugationMap_eq_id, subgroupConjugationMap_eq_id,
    subgroupConjugationMap_eq_id]; rfl

instance subgroupH1ConjugationRepresentation_isTrivial :
    (subgroupH1ConjugationRepresentation M N).IsTrivial where
  out g := by change (subgroupConjugationMap M N g 1).hom = 1; rw [subgroupConjugationMap_eq_id]; rfl

/-- The quotient action is obtained from the proven conjugation action through native descent. -/
def quotientSubgroupH1 : Rep k (G ⧸ N) := by
  letI : Representation.IsTrivial
      ((subgroupH1ConjugationRepresentation M N).comp N.subtype) := {
    out := fun n => by
      change (subgroupH1ConjugationRepresentation M N) n.val = LinearMap.id
      exact Representation.isTrivial_def (subgroupH1ConjugationRepresentation M N) n.val }
  exact (Rep.of (subgroupH1ConjugationRepresentation M N)).ofQuotient N

/-- The quotient action at an actual representative is the computed conjugation map. -/
lemma quotientSubgroupH1_ρ_mk (g : G) :
    (quotientSubgroupH1 M N).ρ ((QuotientGroup.mk' N) g) =
      (subgroupConjugationMap M N g 1).hom := rfl

/-- Quotient-group triviality follows from the coordinate computation before comparisons. -/
instance quotientSubgroupH1_isTrivial : (quotientSubgroupH1 M N).IsTrivial where
  out q := QuotientGroup.induction_on q (fun g => by
    change (quotientSubgroupH1 M N).ρ ((QuotientGroup.mk' N) g) = LinearMap.id
    rw [quotientSubgroupH1_ρ_mk, subgroupConjugationMap_eq_id]
    rfl)

end Commutative

end groupCohomology
