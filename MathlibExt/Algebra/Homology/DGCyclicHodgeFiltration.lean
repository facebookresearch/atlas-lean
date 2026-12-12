/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCyclicHodgeModels

/-!
# The polynomial Hodge filtration of a polynomial cyclic model

For a mixed Hochschild model `M` and a polynomial cyclic model `C` of it, the increasing Hodge step
`F_j` is spanned in each degree `r` by the coefficients `u^{-i}` with `i ≤ j`
(`hodgeSubmodule M r j`, zero for `j < 0`). The cyclic differential `b + uB` keeps `F_j`: `b`
keeps the power of `u` and `uB` lowers it. Each `F_j` is therefore a subcomplex (`step M C j`),
included in the complex of `C` through its term isomorphisms (`stepInclusion`), and
`F_j ⊆ F_{j'}` for `j ≤ j'`. Indexed by `p = -j` over `ℤᵒᵖ`, these steps form a filtration of the
complex of `C` (`hodgeFiltration`).

`WantedExt.AlgebraicGeometry.DGCyclicHodgeModelsWanted.dg_cyclic_hodge_filtration` records this
filtration as a `HodgeFiltrationModel C`, its steps identified with `hodgeSubmodule M r (-p)` by
the identity; it keeps the full name, statement and docstring of the wanted entry it retires, so
its name keeps the wanted entry's underscores (`nolint defsWithUnderscore`).
-/

@[expose] public noncomputable section

namespace MathlibExt.Algebra.Homology.DGCyclicHodgeFiltration

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.Algebra.Homology.DGCyclicMixedModels
open MathlibExt.Algebra.Homology.DGCyclicHodgeModels

universe u

variable {k : Type u} [CommRing k] {A : DGAlgebra k} (M : HochschildMixedModel A)

/-- The coefficient `x u^{-i}` lies in the Hodge step `F_j` when `i ≤ j`. -/
lemma includeCoefficient_mem_hodgeSubmodule (r j : ℤ) (i : ℕ) (hi : (i : ℤ) ≤ j)
    (x : CyclicSummand M r i) : includeCoefficient M r i x ∈ hodgeSubmodule M r j := by
  have hj : ¬ j < 0 := by omega
  have hj' : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg (by omega)
  simp only [hodgeSubmodule, hj, ↓reduceIte]
  exact Submodule.mem_iSup_of_mem (⟨i, by omega⟩ : Fin (j.toNat + 1))
    (LinearMap.mem_range.mpr ⟨x, rfl⟩)

/-- The Hodge steps increase with `j`. -/
lemma hodgeSubmodule_mono (r : ℤ) {j j' : ℤ} (h : j ≤ j') :
    hodgeSubmodule M r j ≤ hodgeSubmodule M r j' := by
  by_cases hj : j < 0
  · simp only [hodgeSubmodule, hj, ↓reduceIte]
    exact bot_le
  · have hj' : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg (by omega)
    simp only [hodgeSubmodule, hj, ↓reduceIte]
    refine iSup_le fun i => ?_
    rintro _ ⟨x, rfl⟩
    exact includeCoefficient_mem_hodgeSubmodule M r j' i.val (by have := i.isLt; omega) x

/-- The cyclic differential `b + uB` maps the Hodge step `F_j` into `F_j`. -/
lemma cyclicDifferential_mem_hodgeSubmodule (r j : ℤ) {x : CyclicValues M r}
    (hx : x ∈ hodgeSubmodule M r j) : cyclicDifferential M r x ∈ hodgeSubmodule M (r + 1) j := by
  by_cases hj : j < 0
  · simp only [hodgeSubmodule, hj, ↓reduceIte, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact zero_mem _
  · have hj' : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg (by omega)
    simp only [hodgeSubmodule, hj, ↓reduceIte] at hx
    have hle : (⨆ i : Fin (j.toNat + 1), LinearMap.range (includeCoefficient M r i.val)) ≤
        (hodgeSubmodule M (r + 1) j).comap (cyclicDifferential M r) := by
      refine iSup_le fun i => ?_
      rintro _ ⟨y, rfl⟩
      have hi : ((i.val : ℕ) : ℤ) ≤ j := by have := i.isLt; omega
      have hd : cyclicDifferential M r (includeCoefficient M r i.val y) =
          internalBlock M r i.val y + connesBlock M r i.val y := by
        simp [cyclicDifferential, includeCoefficient]
      rw [Submodule.mem_comap, hd]
      refine add_mem (includeCoefficient_mem_hodgeSubmodule M (r + 1) j i.val hi _) ?_
      rcases i with ⟨_ | n, hn⟩
      · exact (show connesBlock M r 0 y = 0 from rfl) ▸ zero_mem _
      · exact includeCoefficient_mem_hodgeSubmodule M (r + 1) j n (by push_cast at hi; omega) _
    exact hle hx

/-- The differential of a polynomial cyclic model is the cyclic differential, so the cyclic
differential squares to zero. -/
private lemma cyclicDifferential_comp (C : PolynomialCyclicModel M) (r : ℤ) :
    cyclicDifferential M (r + 1) ∘ₗ cyclicDifferential M r = 0 := by
  have h : ModuleCat.ofHom (cyclicDifferential M r) ≫
      ModuleCat.ofHom (cyclicDifferential M (r + 1)) = 0 := by
    rw [← cancel_epi (C.termIso r).hom, comp_zero, ← Category.assoc, ← C.differential_eq r,
      Category.assoc, ← C.differential_eq (r + 1), ← Category.assoc,
      HomologicalComplex.d_comp_d, zero_comp]
  simpa using congrArg ModuleCat.Hom.hom h

/-- The cyclic differential restricted to the Hodge step `F_j`. -/
def stepDifferential (j r : ℤ) : hodgeSubmodule M r j →ₗ[k] hodgeSubmodule M (r + 1) j :=
  LinearMap.codRestrict _ ((cyclicDifferential M r).comp (hodgeSubmodule M r j).subtype)
    fun x => cyclicDifferential_mem_hodgeSubmodule M r j x.property

/-- The Hodge step `F_j` as a cochain complex. -/
def step (C : PolynomialCyclicModel M) (j : ℤ) : Cochains k :=
  CochainComplex.of (fun r => ModuleCat.of k (hodgeSubmodule M r j))
    (fun r => ModuleCat.ofHom (stepDifferential M j r))
    (fun r => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (by
      simpa [stepDifferential] using
        congrArg (fun f => f x.val) (cyclicDifferential_comp M C r))))

lemma step_d (C : PolynomialCyclicModel M) (j r : ℤ) :
    (step M C j).d r (r + 1) = ModuleCat.ofHom (stepDifferential M j r) := by
  simp only [step, CochainComplex.of_d]

/-- The inclusion of the Hodge step `F_j` into the complex of the polynomial cyclic model. -/
def stepInclusion (C : PolynomialCyclicModel M) (j : ℤ) : step M C j ⟶ C.complex where
  f r := ModuleCat.ofHom (hodgeSubmodule M r j).subtype ≫ (C.termIso r).inv
  comm' := by
    rintro r _ rfl
    have key : (C.termIso r).inv ≫ C.complex.d r (r + 1) =
        ModuleCat.ofHom (cyclicDifferential M r) ≫ (C.termIso (r + 1)).inv := by
      rw [← cancel_mono (C.termIso (r + 1)).hom, Category.assoc, Category.assoc,
        C.differential_eq r, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    refine (Category.assoc _ _ _).trans ?_
    rw [key, step_d]
    rfl

instance (C : PolynomialCyclicModel M) (j : ℤ) : Mono (stepInclusion M C j) :=
  HomologicalComplex.mono_of_mono_f _ fun r => by
    have : Mono (ModuleCat.ofHom (hodgeSubmodule M r j).subtype) :=
      (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
    exact mono_comp (ModuleCat.ofHom (hodgeSubmodule M r j).subtype) (C.termIso r).inv

/-- The inclusion `F_j ⊆ F_{j'}` of Hodge steps, for `j ≤ j'`. -/
def stepMap (C : PolynomialCyclicModel M) {j j' : ℤ} (h : j ≤ j') :
    step M C j ⟶ step M C j' where
  f r := ModuleCat.ofHom (Submodule.inclusion (hodgeSubmodule_mono M r h))
  comm' := by
    rintro r _ rfl
    change ModuleCat.ofHom _ ≫ (step M C j').d r (r + 1) =
      (step M C j).d r (r + 1) ≫ ModuleCat.ofHom _
    rw [step_d, step_d]
    rfl

lemma stepMap_comp_stepInclusion (C : PolynomialCyclicModel M) {j j' : ℤ} (h : j ≤ j') :
    stepMap M C h ≫ stepInclusion M C j' = stepInclusion M C j :=
  HomologicalComplex.hom_ext _ _ fun _ => rfl

/-- The increasing Hodge filtration of the complex of a polynomial cyclic model, with its step
`F_{-p}` at the index `p` of `ℤᵒᵖ`. -/
def hodgeFiltration (C : PolynomialCyclicModel M) : Filtration C.complex ℤᵒᵖ where
  toMonoOver :=
    { obj p := MonoOver.mk (stepInclusion M C (-p.unop))
      map {p q} f := MonoOver.homMk (stepMap M C (show -p.unop ≤ -q.unop by
          have := leOfHom f.unop
          omega)) (stepMap_comp_stepInclusion M C _)
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }

end MathlibExt.Algebra.Homology.DGCyclicHodgeFiltration

namespace WantedExt.AlgebraicGeometry.DGCyclicHodgeModelsWanted

open _root_.CategoryTheory Opposite
open MathlibExt.Algebra.Homology.DGCyclicMixedModels
open MathlibExt.Algebra.Homology.DGCyclicHodgeModels
open MathlibExt.Algebra.Homology.DGCyclicHodgeFiltration

universe u

/-- Assemble the actual increasing polynomial Hodge filtration on that complex. -/
@[nolint defsWithUnderscore]
def dg_cyclic_hodge_filtration (k : Type u) [CommRing k]
    (A : MathlibExt.Algebra.Homology.DGAlgebra k) (M : HochschildMixedModel A)
    (C : PolynomialCyclicModel M) : HodgeFiltrationModel C where
  filtered := ⟨C.complex, hodgeFiltration M C⟩
  baseIso := Iso.refl _
  stepIso _ _ := Iso.refl _
  inclusion_eq p r := by
    change (ModuleCat.ofHom (hodgeSubmodule M r (-p)).subtype ≫ (C.termIso r).inv ≫ 𝟙 _) ≫
        (C.termIso r).hom = 𝟙 _ ≫ ModuleCat.ofHom (hodgeSubmodule M r (-p)).subtype
    simp

end WantedExt.AlgebraicGeometry.DGCyclicHodgeModelsWanted
