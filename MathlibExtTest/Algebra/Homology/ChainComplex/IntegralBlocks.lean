/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.ChainComplex.IntegralBlocks.Integral
import Mathlib.Tactic

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex ChainComplex.AdjacentBlocks
namespace IntegralBlockTests
local notation "Z" => ModuleCat.of ℤ ℤ
local notation "V" => ModuleCat.of ℤ (Fin 2 → ℤ)

-- One matched and one unmatched lower generator, with a nonunit coefficient.
private abbrev v := Pi.basisFun ℤ (Fin 2)
private def arrow : Z ⟶ V := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ ((3 : ℤ) • v 0))
private instance arrowMono : Mono arrow := (ModuleCat.mono_iff_injective _).mpr fun x y h => by
  have e := congrFun h 0
  change x * (3 * v 0 0) = y * (3 * v 0 0) at e
  simpa [v, Pi.basisFun_apply] using e
private def smith : Module.Basis.SmithNormalForm arrow.hom.range (Fin 2) 1 where
  bM := v
  bN := (Module.Basis.singleton (Fin 1) ℤ).map
    (LinearEquiv.ofInjective arrow.hom ((ModuleCat.mono_iff_injective arrow).mp inferInstance))
  f := Fin.castLEEmb (by decide)
  a := fun _ => 3
  snf j := by
    fin_cases j; simp only [Module.Basis.map_apply, Module.Basis.singleton_apply]
    change (1 : ℤ) • ((3 : ℤ) • v 0) = (3 : ℤ) • v 0; exact one_smul ℤ _
private abbrev spare : {i : Fin 2 // i ∉ Set.range smith.f} := ⟨1, by
  rintro ⟨j, hj⟩; fin_cases j; exact (by decide : (0 : Fin 2) ≠ 1) hj⟩
private abbrev e₀ := Sum.inl (0 : Fin 1) (β := {i : Fin 2 // i ∉ Set.range smith.f})
private abbrev e₁ := Sum.inr (α := Fin 1) spare

example : upperBasis arrow smith 0 = (1 : ℤ) := by
  apply ((ModuleCat.mono_iff_injective arrow).mp inferInstance)
  rw [upperBasis_boundary]; change (3 : ℤ) • v 0 = (1 : ℤ) • ((3 : ℤ) • v 0)
  exact (one_smul ..).symm
example : arrow (upperBasis arrow smith 0) 0 = 3 := by
  rw [upperBasis_boundary]; change (3 : ℤ) * v 0 0 = 3; simp [v, Pi.basisFun_apply]
example : arrow (upperBasis arrow smith 0) 1 = 0 := by
  rw [upperBasis_boundary]; change (3 : ℤ) * v 0 1 = 0; simp [v, Pi.basisFun_apply]
example : smith.a 0 ≠ 0 := coefficient_ne arrow smith 0
example : IsColimit (Cofan.mk (double arrow (step 4)) (pieceLeg arrow smith 4)) :=
  piecesColimit arrow smith 4
example : piece arrow smith 4 e₀ = double (multiplier (3 : ℤ)) (step 4) := rfl
example : piece arrow smith 4 e₁ = (single (ModuleCat ℤ) (.down ℕ) 4).obj Z := rfl
example : IsZero ((piece arrow smith 4 e₁).X 5) := isZero_single_obj_X _ _ _ _ (by decide)
example : IsZero ((piece arrow smith 4 e₀).X 3) :=
  isZero_double_X _ (step 4) _ (by decide) (by decide)

-- Follow actual chain components, including the generator of the unmatched single.
example : (doubleXIso₁ arrow (step 4) (by decide)).hom
    ((pieceLeg arrow smith 4 e₁).f 4 ((singleObjXSelf (.down ℕ) 4 Z).inv 7)) 1 = 7 := by
  let z := doubleXIso₁ arrow (step 4) (by decide)
  let u := singleObjXSelf (ComplexShape.down ℕ) 4 Z
  have h : u.inv ≫ (pieceLeg arrow smith 4 e₁).f 4 ≫ z.hom =
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ V (v 1)) := by
    rw [solo_lower]; change u.inv ≫ (u.hom ≫ _ ≫ z.inv) ≫ z.hom = _
    simp only [Category.assoc, z.inv_hom_id, Category.comp_id, u.inv_hom_id_assoc]; rfl
  have x := congrFun (ConcreteCategory.congr_hom h (7 : ℤ)) 1
  exact x.trans (by change (7 : ℤ) * v 1 1 = 7; simp [v, Pi.basisFun_apply])
example : (doubleXIso₁ (multiplier (3 : ℤ)) (step 4) (by decide)).hom
    (((piece arrow smith 4 e₀).d 5 4) ((doubleXIso₀ (multiplier (3 : ℤ)) (step 4)).inv 2)) = 6 := by
  let a := multiplier (3 : ℤ)
  change (doubleXIso₁ a (step 4) (by decide)).hom
    (((double a (step 4)).d 5 4) ((doubleXIso₀ a (step 4)).inv 2)) = 6
  rw [double_d _ _ (by decide)]; simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]; rfl

-- The rank-one summand with boundary three has no generalized inverse over the integers.
example : ¬ ∃ r : Z ⟶ Z, multiplier (3 : ℤ) ≫ r ≫ multiplier (3 : ℤ) = multiplier (3 : ℤ) := by
  rintro ⟨r, h⟩
  have eq := ConcreteCategory.congr_hom h (1 : ℤ)
  change r (1 * 3 : ℤ) * 3 = 1 * 3 at eq
  have hr := r.hom.map_smul (3 : ℤ) (1 : ℤ)
  change r (3 * 1 : ℤ) = 3 * r (1 : ℤ) at hr
  have h₃ : (r 3 : ℤ) = 3 * (r 1 : ℤ) := by simpa only [mul_one] using hr
  have bad : (3 * (r 1 : ℤ)) * 3 = 3 := by simpa only [one_mul, h₃] using eq
  apply (by decide : ¬ (9 : ℤ) ∣ 3)
  exact ⟨r 1, bad.symm.trans (by ring)⟩

-- Part (a) admits an infinite-rank term and arbitrarily many nonzero degrees.
private abbrev large := ModuleCat.of ℤ (ℕ →₀ ℤ)
private abbrev unbounded := ChainComplex.of (fun _ : ℕ => large) (fun _ => 0) (fun _ => by simp)
private instance freeLarge (i : ℕ) : Module.Free ℤ (unbounded.X i) :=
  inferInstanceAs (Module.Free ℤ (ℕ →₀ ℤ))
example : (∐ fun n => block unbounded n) ≅ unbounded := decomposition unbounded
example (n : ℕ) : Sigma.ι (block unbounded) n ≫ (decomposition unbounded).hom =
    leg unbounded (termSplitting unbounded) n := inclusion_decomposition ..

variable (K : ChainComplex (ModuleCat ℤ) ℕ) [∀ i, Module.Free ℤ (K.X i)]
variable [∀ i, Module.Finite ℤ (K.X i)]
example (n : ℕ) (j : Fin (layer K n).columns) : 0 < (layer K n).bases.a j := (layer K n).positive j
example (n i : ℕ) (h : i < (layer K n).columns) (hs : i + 1 < (layer K n).columns) :
    (layer K n).bases.a ⟨i, h⟩ ∣ (layer K n).bases.a ⟨i + 1, hs⟩ := (layer K n).divides ..
example : (∐ elementary K) ≅ K := elementaryDecomposition K
example (j) : generatorLeg K j ≫ generatorProjection K j = 𝟙 _ := generatorLeg_projection K j
example (i j) (h : i ≠ j) : generatorLeg K i ≫ generatorProjection K j = 0 :=
  generatorLeg_other K h

end IntegralBlockTests
