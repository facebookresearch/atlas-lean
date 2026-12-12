/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGPolynomialCyclicComplex
public import MathlibExt.Algebra.Homology.DGCyclicHodgeFiltration
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact

/-!
# The associated graded comparison of a Hodge filtration model

Let `H` be a Hodge filtration model on a polynomial cyclic model `C` of a mixed Hochschild model
`M`, with Hochschild total complex `T`. Through the step isomorphisms of `H`, its step at index
`-j` is the Hodge step `F_j` (the coefficients `u^{-i}` with `i ≤ j`) and its step at `-j + 1` is
`F_{j-1}`. Taking the `u^{-j}` coefficient is a map of complexes `F_j → T⟦2j⟧`
(`coefficientMap`): on `F_j` the coefficient of `uB` at `u^{-j}` vanishes, so the coefficient of
`b + uB` is `b` of the coefficient. It vanishes on `F_{j-1}`, is onto in every degree, and its
kernel in every degree is `F_{j-1}`, so `F_{j-1} → F_j → T⟦2j⟧` is a short exact sequence of
complexes (`gradedShortComplex_shortExact`). Mathlib's map from the mapping cone of the first map
to the third term (`CochainComplex.mappingCone.descShortComplex`) is then a quasi-isomorphism.

`WantedExt.AlgebraicGeometry.DGCyclicHodgeModelsWanted.dg_cyclic_associated_graded_comparison`
records this map as an `AssociatedGradedComparison H j`: it is the `u^{-j}` coefficient on the
second cone summand and zero on the first. It keeps the full name, statement and docstring of the
wanted entry it retires, so its name keeps the wanted entry's underscores
(`nolint defsWithUnderscore`).
-/

@[expose] public noncomputable section

namespace MathlibExt.Algebra.Homology.DGCyclicAssociatedGraded

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.Algebra.Homology.DGCyclicMixedModels
open MathlibExt.Algebra.Homology.DGCyclicHodgeModels
open MathlibExt.Algebra.Homology.DGPolynomialCyclicComplex
open MathlibExt.Algebra.Homology.DGCyclicHodgeFiltration

universe u

variable {k : Type u} [CommRing k] {A : DGAlgebra k} (M : HochschildMixedModel A)

lemma component_includeCoefficient_self (r : ℤ) (i : ℕ) (y : CyclicSummand M r i) :
    DirectSum.component k ℕ (CyclicSummand M r) i (includeCoefficient M r i y) = y :=
  DirectSum.component.lof_self k i y

lemma component_includeCoefficient_ne (r : ℤ) {i j : ℕ} (h : i ≠ j) (y : CyclicSummand M r i) :
    DirectSum.component k ℕ (CyclicSummand M r) j (includeCoefficient M r i y) = 0 := by
  rw [includeCoefficient, DirectSum.component.of, dite_eq_right_iff.mpr fun h' => absurd h' h]

lemma hodgeSubmodule_natCast (r : ℤ) (j : ℕ) :
    hodgeSubmodule M r j = ⨆ i : Fin (j + 1), LinearMap.range (includeCoefficient M r i.val) := by
  simp [hodgeSubmodule]

/-- On `F_j`, the `u^{-j}` coefficient of `b + uB` is `b` of the `u^{-j}` coefficient. -/
lemma component_cyclicDifferential (r : ℤ) (j : ℕ) {x : CyclicValues M r}
    (hx : x ∈ hodgeSubmodule M r j) :
    DirectSum.component k ℕ (CyclicSummand M (r + 1)) j (cyclicDifferential M r x) =
      (M.total.complex.d (r + 2 * (j : ℤ)) (r + 1 + 2 * (j : ℤ))).hom
        (DirectSum.component k ℕ (CyclicSummand M r) j x) := by
  rw [hodgeSubmodule_natCast] at hx
  have key : (⨆ i : Fin (j + 1), LinearMap.range (includeCoefficient M r i.val)) ≤ LinearMap.ker
      ((DirectSum.component k ℕ (CyclicSummand M (r + 1)) j).comp (cyclicDifferential M r) -
        (M.total.complex.d (r + 2 * (j : ℤ)) (r + 1 + 2 * (j : ℤ))).hom.comp
          (DirectSum.component k ℕ (CyclicSummand M r) j)) := by
    refine iSup_le fun i => ?_
    rintro _ ⟨y, rfl⟩
    rcases i with ⟨i, hi⟩
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
      cyclicDifferential_includeCoefficient, map_add, internalBlock_apply, sub_eq_zero]
    rcases (by omega : i = j ∨ i < j) with rfl | hlt
    · rw [component_includeCoefficient_self, component_includeCoefficient_self]
      cases i with
      | zero => rw [connesBlock_zero_apply, map_zero, add_zero]
      | succ n =>
        rw [connesBlock_succ_apply, component_includeCoefficient_ne M _ (by omega), add_zero]
    · rw [component_includeCoefficient_ne M _ hlt.ne, component_includeCoefficient_ne M _ hlt.ne,
        map_zero, zero_add]
      cases i with
      | zero => rw [connesBlock_zero_apply, map_zero]
      | succ n => rw [connesBlock_succ_apply, component_includeCoefficient_ne M _ (by omega)]
  have := key hx
  rwa [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this

/-- The `u^{-j}` coefficient vanishes on `F_m` for `m < j`. -/
lemma component_eq_zero_of_mem (r m : ℤ) (j : ℕ) (h : m < j) {x : CyclicValues M r}
    (hx : x ∈ hodgeSubmodule M r m) : DirectSum.component k ℕ (CyclicSummand M r) j x = 0 := by
  by_cases hm : m < 0
  · simp only [hodgeSubmodule, hm, ↓reduceIte, Submodule.mem_bot] at hx
    rw [hx, map_zero]
  · simp only [hodgeSubmodule, hm, ↓reduceIte] at hx
    refine (iSup_le (fun i => ?_) : _ ≤ LinearMap.ker
      (DirectSum.component k ℕ (CyclicSummand M r) j)) hx
    rintro _ ⟨y, rfl⟩
    exact component_includeCoefficient_ne M r (by have := i.isLt; omega) y

/-- An element of `F_j` whose `u^{-j}` coefficient vanishes lies in `F_{j-1}`. -/
lemma mem_hodgeSubmodule_pred (r : ℤ) (j : ℕ) {x : CyclicValues M r}
    (hx : x ∈ hodgeSubmodule M r j) (h0 : DirectSum.component k ℕ (CyclicSummand M r) j x = 0) :
    x ∈ hodgeSubmodule M r ((j : ℤ) - 1) := by
  have key : hodgeSubmodule M r j ≤ (hodgeSubmodule M r ((j : ℤ) - 1)).comap
      (LinearMap.id - (includeCoefficient M r j).comp
        (DirectSum.component k ℕ (CyclicSummand M r) j)) := by
    rw [hodgeSubmodule_natCast]
    refine iSup_le fun i => ?_
    rintro _ ⟨y, rfl⟩
    rcases i with ⟨i, hi⟩
    rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
    rcases (by omega : i = j ∨ i < j) with rfl | hlt
    · rw [component_includeCoefficient_self, sub_self]
      exact zero_mem _
    · rw [component_includeCoefficient_ne M _ hlt.ne, map_zero, sub_zero]
      exact includeCoefficient_mem_hodgeSubmodule M r _ i (by omega) y
  have := key hx
  rwa [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, h0,
    map_zero, sub_zero] at this

variable {M} {C : PolynomialCyclicModel M} (H : HodgeFiltrationModel C)

/-- The step of `H` at `p`, in degree `r`, mapped into the polynomial cyclic values. -/
def stepEmbedding (p r : ℤ) :
    (H.filtered.filtration.obj (op p)).X r ⟶ ModuleCat.of k (CyclicValues M r) :=
  (H.filtered.filtration.ι.app (op p) ≫ H.baseIso.hom).f r ≫ (C.termIso r).hom

lemma stepEmbedding_apply (p r : ℤ) (x : (H.filtered.filtration.obj (op p)).X r) :
    (stepEmbedding H p r).hom x = ((H.stepIso p r).hom.hom x).val := by
  rw [stepEmbedding, H.inclusion_eq]
  rfl

lemma stepEmbedding_mem (p r : ℤ) (x : (H.filtered.filtration.obj (op p)).X r) :
    (stepEmbedding H p r).hom x ∈ hodgeSubmodule M r (-p) := by
  rw [stepEmbedding_apply]
  exact Subtype.property _

lemma stepEmbedding_injective (p r : ℤ) : Function.Injective (stepEmbedding H p r).hom := by
  intro x y hxy
  rw [stepEmbedding_apply, stepEmbedding_apply] at hxy
  exact (ModuleCat.mono_iff_injective (H.stepIso p r).hom).mp inferInstance (Subtype.ext hxy)

lemma stepEmbedding_stepIso_inv (p r : ℤ) (y : hodgeSubmodule M r (-p)) :
    (stepEmbedding H p r).hom ((H.stepIso p r).inv.hom y) = y.val := by
  rw [stepEmbedding_apply]
  exact congrArg Subtype.val (Iso.inv_hom_id_apply (H.stepIso p r) y)

lemma stepEmbedding_d (p r : ℤ) :
    (H.filtered.filtration.obj (op p)).d r (r + 1) ≫ stepEmbedding H p (r + 1) =
      stepEmbedding H p r ≫ ModuleCat.ofHom (cyclicDifferential M r) := by
  simp only [stepEmbedding, Category.assoc]
  rw [← Category.assoc, ← HomologicalComplex.Hom.comm, Category.assoc, C.differential_eq]

private lemma consecutiveInclusion_ι (j : ℕ) :
    consecutiveInclusion H j ≫ H.filtered.filtration.ι.app (op (-(j : ℤ))) =
      H.filtered.filtration.ι.app (op (-(j : ℤ) + 1)) := by
  rw [consecutiveInclusion, H.filtered.filtration.ι.naturality]
  exact Category.comp_id _

lemma consecutiveInclusion_stepEmbedding (j : ℕ) (r : ℤ) :
    (consecutiveInclusion H j).f r ≫ stepEmbedding H (-(j : ℤ)) r =
      stepEmbedding H (-(j : ℤ) + 1) r := by
  rw [stepEmbedding, stepEmbedding, ← consecutiveInclusion_ι H j]
  simp only [HomologicalComplex.comp_f, Category.assoc]

lemma coefficientProjection_apply (j : ℕ) (r : ℤ) (x) :
    (coefficientProjection H j r).hom x =
      DirectSum.component k ℕ (CyclicSummand M r) j ((stepEmbedding H (-(j : ℤ)) r).hom x) :=
  rfl

lemma coefficientProjection_d (j : ℕ) (r : ℤ) :
    (H.filtered.filtration.obj (op (-(j : ℤ)))).d r (r + 1) ≫ coefficientProjection H j (r + 1) =
      coefficientProjection H j r ≫ M.total.complex.d (r + 2 * (j : ℤ)) (r + 1 + 2 * (j : ℤ)) := by
  ext x
  have hx : (stepEmbedding H (-(j : ℤ)) r).hom x ∈ hodgeSubmodule M r j := by
    have := stepEmbedding_mem H (-(j : ℤ)) r x
    rwa [neg_neg] at this
  exact (congrArg (DirectSum.component k ℕ (CyclicSummand M (r + 1)) j)
    (congrArg (fun φ => φ.hom x) (stepEmbedding_d H (-(j : ℤ)) r))).trans
      (component_cyclicDifferential M r j hx)

lemma consecutiveInclusion_coefficientProjection (j : ℕ) (r : ℤ) :
    (consecutiveInclusion H j).f r ≫ coefficientProjection H j r = 0 := by
  ext x
  refine (congrArg (fun φ => DirectSum.component k ℕ (CyclicSummand M r) j (φ.hom x))
    (consecutiveInclusion_stepEmbedding H j r)).trans ?_
  exact component_eq_zero_of_mem M r _ j (by omega) (stepEmbedding_mem H _ r x)

lemma coefficientProjection_surjective (j : ℕ) (r : ℤ) :
    Function.Surjective (coefficientProjection H j r).hom := by
  intro y
  refine ⟨(H.stepIso (-(j : ℤ)) r).inv.hom ⟨includeCoefficient M r j y, ?_⟩, ?_⟩
  · rw [neg_neg]
    exact includeCoefficient_mem_hodgeSubmodule M r j j le_rfl y
  · rw [coefficientProjection_apply, stepEmbedding_stepIso_inv]
    exact component_includeCoefficient_self M r j y

/-- The `u^{-j}` coefficient as a map of complexes from the step of `H` at `-j` to the shifted
Hochschild total complex. -/
def coefficientMap (j : ℕ) :
    H.filtered.filtration.obj (op (-(j : ℤ))) ⟶ M.total.complex⟦2 * (j : ℤ)⟧ where
  f r := coefficientProjection H j r ≫
    (M.total.complex.shiftFunctorObjXIso (2 * (j : ℤ)) r (r + 2 * (j : ℤ)) rfl).inv
  comm' := by
    rintro r _ rfl
    rw [CochainComplex.shiftFunctor_obj_d', Int.negOnePow_two_mul, one_smul]
    ext x
    exact (congrArg (fun φ => φ.hom x) (coefficientProjection_d H j r)).symm

/-- The short complex of the consecutive inclusion of steps of `H` followed by the `u^{-j}`
coefficient. -/
def gradedShortComplex (j : ℕ) : ShortComplex (Cochains k) :=
  ShortComplex.mk (consecutiveInclusion H j) (coefficientMap H j)
    (HomologicalComplex.hom_ext _ _ fun r => by
      change (consecutiveInclusion H j).f r ≫ coefficientProjection H j r ≫ _ = 0
      rw [← Category.assoc, consecutiveInclusion_coefficientProjection, zero_comp])

lemma gradedShortComplex_shortExact (j : ℕ) : (gradedShortComplex H j).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun r => ?_
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x₂ hx₂
    have h0 : DirectSum.component k ℕ (CyclicSummand M r) j
        ((stepEmbedding H (-(j : ℤ)) r).hom x₂) = 0 := hx₂
    have hmem : (stepEmbedding H (-(j : ℤ)) r).hom x₂ ∈
        hodgeSubmodule M r (-(-(j : ℤ) + 1)) := by
      have h1 := stepEmbedding_mem H (-(j : ℤ)) r x₂
      rw [neg_neg] at h1
      have h2 := mem_hodgeSubmodule_pred M r j h1 h0
      rwa [show -(-(j : ℤ) + 1) = (j : ℤ) - 1 by ring]
    refine ⟨(H.stepIso (-(j : ℤ) + 1) r).inv.hom ⟨_, hmem⟩, ?_⟩
    apply stepEmbedding_injective H (-(j : ℤ)) r
    exact (congrArg (fun φ => φ.hom ((H.stepIso (-(j : ℤ) + 1) r).inv.hom ⟨_, hmem⟩))
      (consecutiveInclusion_stepEmbedding H j r)).trans (stepEmbedding_stepIso_inv H _ r _)
  · change Mono ((consecutiveInclusion H j).f r)
    have : Mono (stepEmbedding H (-(j : ℤ) + 1) r) :=
      (ModuleCat.mono_iff_injective _).mpr (stepEmbedding_injective H _ r)
    exact mono_of_mono_fac (consecutiveInclusion_stepEmbedding H j r)
  · change Epi (coefficientProjection H j r ≫ _)
    refine (ModuleCat.epi_iff_surjective _).mpr fun y => ?_
    obtain ⟨x, hx⟩ := coefficientProjection_surjective H j r
      ((M.total.complex.shiftFunctorObjXIso (2 * (j : ℤ)) r (r + 2 * (j : ℤ)) rfl).hom.hom y)
    exact ⟨x, (congrArg _ hx).trans (Iso.hom_inv_id_apply _ y)⟩

end MathlibExt.Algebra.Homology.DGCyclicAssociatedGraded

namespace WantedExt.AlgebraicGeometry.DGCyclicHodgeModelsWanted

open _root_.CategoryTheory
open MathlibExt.Algebra.Homology.DGCyclicMixedModels
open MathlibExt.Algebra.Homology.DGCyclicHodgeModels
open MathlibExt.Algebra.Homology.DGCyclicAssociatedGraded

universe u

/-- The actual associated-graded map is the fixed u^-j cone projection to Hochschild. -/
@[nolint defsWithUnderscore]
def dg_cyclic_associated_graded_comparison (k : Type u) [CommRing k]
    (A : MathlibExt.Algebra.Homology.DGAlgebra k) (M : HochschildMixedModel A)
    (C : PolynomialCyclicModel M) (H : HodgeFiltrationModel C) (j : ℕ) :
    AssociatedGradedComparison H j where
  map := CochainComplex.mappingCone.descShortComplex (gradedShortComplex H j)
  right_eq r := by
    have h : (CochainComplex.mappingCone.inr (consecutiveInclusion H j)).f r ≫
        (CochainComplex.mappingCone.descShortComplex (gradedShortComplex H j)).f r =
          (coefficientMap H j).f r :=
      congrArg (fun φ => HomologicalComplex.Hom.f φ r)
        (CochainComplex.mappingCone.inr_descShortComplex (gradedShortComplex H j))
    have h2 : (CochainComplex.mappingCone.inr (consecutiveInclusion H j)).f r ≫
        (CochainComplex.mappingCone.descShortComplex (gradedShortComplex H j)).f r ≫
          (M.total.complex.shiftFunctorObjXIso (2 * (j : ℤ)) r (r + 2 * (j : ℤ)) rfl).hom =
        (coefficientMap H j).f r ≫
          (M.total.complex.shiftFunctorObjXIso (2 * (j : ℤ)) r (r + 2 * (j : ℤ)) rfl).hom :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)
    refine h2.trans ?_
    change (coefficientProjection H j r ≫ _) ≫ _ = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  left_eq r :=
    CochainComplex.mappingCone.inl_v_descShortComplex_f (gradedShortComplex H j) _ _ _
  quasiIso :=
    CochainComplex.mappingCone.quasiIso_descShortComplex (gradedShortComplex_shortExact H j)

end WantedExt.AlgebraicGeometry.DGCyclicHodgeModelsWanted
