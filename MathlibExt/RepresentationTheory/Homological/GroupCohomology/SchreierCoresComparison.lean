/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.GroupCohomology.Corestriction
public import
  MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierTransferDegreeTwoIndependence
public import Mathlib.Logic.Equiv.Set

/-!
# Comparing Schreier transfer with degree-two corestriction

A left-coset section used by `Cores` determines a right transversal by taking
the inverses of its representatives. Its Schreier factors are precisely the
subgroup components supplied by `Cores.Transversal.lam`.

Reindexing by that section identifies the binary cochain formulas. The explicit
degree-two change-of-transversal boundary then identifies the transfer computed
using any right transversal with `Cores.cores`. The arbitrary right transversal
is not required to contain the identity.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped BigOperators

namespace groupCohomology

namespace Cores.Transversal

variable {G : Type*} [Group G] {H : Subgroup G} (τ : Cores.Transversal H)

/-- The inverses of the representatives of a left-coset section form a right transversal. -/
def toRightTransversal : H.RightTransversal :=
  ⟨Set.range (fun q : G ⧸ H => (τ.σ q)⁻¹), by
    apply Subgroup.isComplement_iff_existsUnique.mpr
    intro g
    refine ⟨(τ.lam g,
      ⟨(τ.σ (Cores.Transversal.qinv (H := H) g))⁻¹,
        ⟨Cores.Transversal.qinv (H := H) g, rfl⟩⟩), τ.lam_mul_σ_inv g, ?_⟩
    rintro ⟨h, t⟩ ht
    obtain ⟨q, hq⟩ := t.property
    have hg : g = (h : G) * (τ.σ q)⁻¹ :=
      ht.symm.trans (congrArg (fun x : G => (h : G) * x) hq.symm)
    have hh : h = τ.lam g :=
      Subtype.ext (τ.coe_lam_eq_of_eq h.property hg).symm
    refine Prod.ext hh (Subtype.ext ?_)
    have hp : (h : G) * (t : G) =
        (h : G) * (τ.σ (Cores.Transversal.qinv (H := H) g))⁻¹ := by
      rw [ht, hh]
      exact (τ.lam_mul_σ_inv g).symm
    exact mul_left_cancel hp⟩

/-- Taking inverses preserves injectivity of the representative function of a left-coset section. -/
theorem inverseRepresentative_injective :
    Function.Injective (fun q : G ⧸ H => (τ.σ q)⁻¹) := by
  intro q q' h
  have hσ : τ.σ q = τ.σ q' := by
    simpa only [inv_inv] using congrArg (fun x : G => x⁻¹) h
  have hq := congrArg (fun x : G => (x : G ⧸ H)) hσ
  simpa only [τ.mk_σ] using hq

/-- Reindex a left-coset quotient by the inverse representatives in its right transversal. -/
def rightTransversalEquiv : (G ⧸ H) ≃ (τ.toRightTransversal : Set G) :=
  Equiv.ofInjective (fun q : G ⧸ H => (τ.σ q)⁻¹) (inverseRepresentative_injective τ)

@[simp]
theorem rightTransversalEquiv_coe (q : G ⧸ H) :
    (τ.rightTransversalEquiv q : G) = (τ.σ q)⁻¹ := rfl

/-- The Schreier subgroup factor of the inverse-section transversal is the `Cores` component. -/
theorem schreierFactor_eq_lam (t : (τ.toRightTransversal : Set G)) (g : G) :
    τ.toRightTransversal.schreierFactor t g = τ.lam ((t : G) * g) := by
  obtain ⟨q, hq⟩ := (τ.toRightTransversal.schreierRep t g).property
  apply Subtype.ext
  symm
  apply τ.coe_lam_eq_of_eq (τ.toRightTransversal.schreierFactor t g).property
  exact (τ.toRightTransversal.schreierFactor_mul_schreierRep t g).symm.trans
    (congrArg (fun x : G => (τ.toRightTransversal.schreierFactor t g : G) * x) hq.symm)

/-- The next factor is the quotient of the two successive `Cores` subgroup components. -/
theorem schreierFactor_next_eq (t : (τ.toRightTransversal : Set G)) (g₁ g₂ : G) :
    τ.toRightTransversal.schreierFactor
        (τ.toRightTransversal.schreierRep t g₁) g₂ =
      (τ.lam ((t : G) * g₁))⁻¹ * τ.lam ((t : G) * g₁ * g₂) := by
  calc
    τ.toRightTransversal.schreierFactor
        (τ.toRightTransversal.schreierRep t g₁) g₂ =
        (τ.toRightTransversal.schreierFactor t g₁)⁻¹ *
          τ.toRightTransversal.schreierFactor t (g₁ * g₂) := by
      rw [τ.toRightTransversal.schreierFactor_mul]
      simp only [inv_mul_cancel_left]
    _ = (τ.lam ((t : G) * g₁))⁻¹ * τ.lam ((t : G) * g₁ * g₂) := by
      rw [τ.schreierFactor_eq_lam, τ.schreierFactor_eq_lam, mul_assoc]

end Cores.Transversal

universe u

variable {k G : Type u} [CommRing k] [Group G] {H : Subgroup G}

noncomputable local instance comparisonRightTransversalFintype
    (T : H.RightTransversal) [H.FiniteIndex] : Fintype (T : Set G) :=
  @Fintype.ofFinite (T : Set G) (T.2.finite_right)

noncomputable local instance comparisonLeftQuotientFintype [H.FiniteIndex] :
    Fintype (G ⧸ H) := Fintype.ofFinite _

/-- On the inverse-section right transversal, the two binary cochain transfers agree literally.

This holds on every binary cochain, before restricting to cocycles or passing to cohomology. -/
theorem corestrictionCochainTwo_eq_cor₂ (A : Rep k G) (τ : Cores.Transversal H)
    [H.FiniteIndex] (f : H × H → A) :
    corestrictionCochainTwo A τ.toRightTransversal f = Cores.cor₂ A τ f := by
  classical
  funext p
  rcases p with ⟨g₁, g₂⟩
  rw [corestrictionCochainTwo_apply, Cores.cor₂_apply]
  symm
  refine Fintype.sum_equiv τ.rightTransversalEquiv _ _ ?_
  intro q
  rw [τ.schreierFactor_next_eq, τ.schreierFactor_eq_lam]
  simp only [τ.rightTransversalEquiv_coe, inv_inv]

/-- Degree-two Schreier transfer agrees with `Cores` for every right transversal.

The left-coset section is the existing `Cores` input. No normalization of the arbitrary right
transversal is required: the explicit degree-two boundary proves its independence first. -/
theorem corestrictionH2OfRightTransversal_eq_cores (A : Rep k G)
    (T : H.RightTransversal) (τ : Cores.Transversal H) [H.FiniteIndex] :
    corestrictionH2OfRightTransversal A T = Cores.cores A τ := by
  rw [corestrictionH2OfRightTransversal_independent A T τ.toRightTransversal]
  apply LinearMap.ext
  intro x
  induction x using H2_induction_on with
  | h z =>
      rw [corestrictionH2OfRightTransversal_H2π, Cores.cores_H2π]
      apply congrArg (fun w : cocycles₂ A => H2π A w)
      apply Subtype.ext
      exact corestrictionCochainTwo_eq_cor₂ A τ z

end groupCohomology
