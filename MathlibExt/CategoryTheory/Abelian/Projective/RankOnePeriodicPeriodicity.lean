/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.RankOnePeriodicYonedaUnit

/-!
# Native higher Yoneda periodicity and coefficient naturality

The actual signed Yoneda unit induces a bijection in every positive Ext
degree. This follows from its original coefficient-cycle characteristic
and the native boundary criterion. These maps form a natural isomorphism
between the existing covariant Ext functors.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w u

namespace CategoryTheory.ProjectiveResolution.RankOnePeriodic

variable {R : Type u} [CommRing R]
variable [HasExt.{w} (ModuleCat.{u} R)]
variable {A : ModuleCat.{u} R} (P : ProjectiveResolution A)
variable (a : R) (e : ∀ n : ℕ, P.complex.X n ≅ regular R)
variable (he : ∀ n : ℕ, P.complex.d (n + 1) n ≫ (e n).hom =
  (e (n + 1)).hom ≫ scalarMap a)

/-- Precomposition by the actual original signed Yoneda unit. -/
def periodMap (M : ModuleCat.{u} R) (n : ℕ) :
    Ext.{w} A M (n + 1) →+ Ext.{w} A M (n + 2) :=
  Ext.precomp (yonedaUnit P a e he) M (show 1 + (n + 1) = n + 2 by omega)

theorem periodMap_positiveClass (M : ModuleCat.{u} R) (n : ℕ) (x : cycles a M) :
    periodMap P a e he M n (positiveClass P a e he M n x) =
      positiveClass P a e he M (n + 1) ((n + 1 : ℤ).negOnePow • x) :=
  yonedaUnit_comp_positiveClass P a e he M n x

private theorem sign_squared (n : ℕ) :
    (n + 1 : ℤ).negOnePow * (n + 1 : ℤ).negOnePow = 1 := by
  rw [← Int.negOnePow_add]
  exact Int.negOnePow_even _ ⟨(n + 1 : ℤ), rfl⟩

/-- The actual signed higher product is injective by the same original boundary subgroup. -/
theorem periodMap_injective (M : ModuleCat.{u} R) (n : ℕ) :
    Function.Injective (periodMap P a e he M n) := by
  intro α β h
  obtain ⟨x, rfl⟩ := positiveClass_surjective P a e he M n α
  obtain ⟨y, rfl⟩ := positiveClass_surjective P a e he M n β
  rw [periodMap_positiveClass, periodMap_positiveClass] at h
  have h' := congrArg (fun z : Ext.{w} A M (n + 2) => (n + 1 : ℤ).negOnePow • z) h
  have hxy : positiveClass P a e he M (n + 1) x =
      positiveClass P a e he M (n + 1) y := by
    simpa only [← positiveClass_units_smul, smul_smul, sign_squared, one_smul] using h'
  exact (positiveClass_eq_iff P a e he M n (n + 1) x y).2 hxy

/-- The same original coefficient sign gives a preimage for every higher native class. -/
theorem periodMap_surjective (M : ModuleCat.{u} R) (n : ℕ) :
    Function.Surjective (periodMap P a e he M n) := by
  intro β
  obtain ⟨y, hy⟩ := positiveClass_surjective P a e he M (n + 1) β
  refine ⟨positiveClass P a e he M n ((n + 1 : ℤ).negOnePow • y), ?_⟩
  rw [periodMap_positiveClass]
  simpa only [smul_smul, sign_squared, one_smul] using hy

/-- The actual native Yoneda map is the computed positive-degree period equivalence. -/
def periodEquiv (M : ModuleCat.{u} R) (n : ℕ) :
    Ext.{w} A M (n + 1) ≃+ Ext.{w} A M (n + 2) :=
  AddEquiv.ofBijective (periodMap P a e he M n)
    ⟨periodMap_injective P a e he M n, periodMap_surjective P a e he M n⟩

@[simp] theorem periodEquiv_apply (M : ModuleCat.{u} R) (n : ℕ)
    (α : Ext.{w} A M (n + 1)) : periodEquiv P a e he M n α =
      (yonedaUnit P a e he).comp α (by omega) := rfl

/-- Original coefficient maps commute with the actual period map by native Yoneda associativity. -/
theorem periodMap_coefficient {M N : ModuleCat.{u} R} (f : M ⟶ N)
    (n : ℕ) (α : Ext.{w} A M (n + 1)) :
    periodMap P a e he N n (α.comp (Ext.mk₀ f) (add_zero (n + 1))) =
      (periodMap P a e he M n α).comp (Ext.mk₀ f) (add_zero (n + 2)) := by
  change (yonedaUnit P a e he).comp (α.comp (Ext.mk₀ f) (by omega)) (by omega) =
    ((yonedaUnit P a e he).comp α (by omega)).comp (Ext.mk₀ f) (by omega)
  exact (Ext.comp_assoc _ _ _ (by omega) (by omega) (by omega)).symm

/-- The actual unit action is a natural isomorphism of the existing covariant Ext functors. -/
def periodNatIso (n : ℕ) : extFunctorObj A (n + 1) ≅ extFunctorObj A (n + 2) :=
  NatIso.ofComponents (fun M => (periodEquiv P a e he M n).toAddCommGrpIso) (by
    intro M N f
    ext α
    change periodMap P a e he N n (α.comp (Ext.mk₀ f) (add_zero (n + 1))) =
      (periodMap P a e he M n α).comp (Ext.mk₀ f) (add_zero (n + 2))
    exact periodMap_coefficient P a e he f n α)

/-- Two actual period maps retain the actual degree-two Yoneda square. -/
theorem periodMap_twice (M : ModuleCat.{u} R) (n : ℕ) (α : Ext.{w} A M (n + 1)) :
    periodMap P a e he M (n + 1) (periodMap P a e he M n α) =
      ((yonedaUnit P a e he).comp (yonedaUnit P a e he) rfl).comp α
        (show 2 + (n + 1) = n + 3 by omega) := by
  change (yonedaUnit P a e he).comp ((yonedaUnit P a e he).comp α (by omega)) (by omega) = _
  exact (Ext.comp_assoc _ _ _ rfl (by omega) (by omega)).symm

end CategoryTheory.ProjectiveResolution.RankOnePeriodic
