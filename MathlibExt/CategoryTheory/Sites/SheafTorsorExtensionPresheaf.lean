/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic
public import MathlibExt.CategoryTheory.Sites.SheafTorsor

/-!
# The presheaf extension attached to a torsor under a sheaf of modules

Let `M` be a sheaf of `R`-modules on a site and `P` an `M`-torsor
(`CategoryTheory.SheafTorsor`). This file builds the presheaf of `R`-modules whose sections over
`U` are `(M(U) × R[P(U)]) ⧸ ⟨(m, [p] - [p · m])⟩`, so that `[p · m] = [p] + m`, with the maps
`M ⟶ extensionPresheaf`, `m ↦ (m, 0)`, and `extensionPresheaf ⟶ R` to the constant presheaf,
induced by the augmentation `R[P(U)] → R`, `[p] ↦ 1`. Its sheafification is the extension
`0 → M → E_P → R → 0` of `CategoryTheory.SheafTorsor.extensionSequence`.

* `CategoryTheory.SheafTorsor.extensionPresheafSequence`: the presheaf short complex
  `M ⟶ extensionPresheaf ⟶ R`;
* `CategoryTheory.SheafTorsor.extensionPresheafSequence_exact`: it is exact;
* `CategoryTheory.SheafTorsor.extensionPresheafι_app_injective`: its first map is injective on
  sections.

Over `U` with `P(U)` nonempty, a point `p₀ ∈ P(U)` identifies `P(U)` with `M(U)`, and the class of
`(m, g)` is that of `(m + Σ g(q) (q - p₀), (Σ g(q)) [p₀])`; over `U` with `P(U)` empty there are no
relations and no basis elements.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Opposite Limits

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type w} [Ring R]
  {M : Sheaf J (ModuleCat.{w} R)}

namespace SheafTorsor

variable (T : SheafTorsor M)

/-- The relations `(m, [p] - [p · m])` over `U`, whose quotient identifies `[p · m]` with
`[p] + m`. -/
noncomputable def relations (U : Cᵒᵖ) : Submodule R (M.obj.obj U × (T.P.obj.obj U →₀ R)) :=
  Submodule.span R (Set.range fun x : T.P.obj.obj U × M.obj.obj U ↦
    (x.2, Finsupp.single x.1 1 - Finsupp.single (T.act U x.1 x.2) 1))

/-- The sections `(M(U) × R[P(U)]) ⧸ ⟨(m, [p] - [p · m])⟩` of the presheaf `extensionPresheaf`. -/
abbrev Sections (U : Cᵒᵖ) := (M.obj.obj U × (T.P.obj.obj U →₀ R)) ⧸ T.relations U

/-- Restriction of `M(U) × R[P(U)]` along `f : U ⟶ V`. -/
noncomputable def restrict {U V : Cᵒᵖ} (f : U ⟶ V) :
    (M.obj.obj U × (T.P.obj.obj U →₀ R)) →ₗ[R] (M.obj.obj V × (T.P.obj.obj V →₀ R)) :=
  (M.obj.map f).hom.prodMap (Finsupp.lmapDomain R R (T.P.obj.map f))

-- Restriction, componentwise.
@[simp]
lemma restrict_apply {U V : Cᵒᵖ} (f : U ⟶ V) (m : M.obj.obj U) (g : T.P.obj.obj U →₀ R) :
    T.restrict f (m, g) = ((M.obj.map f).hom m, Finsupp.mapDomain (T.P.obj.map f) g) := rfl

-- Restriction preserves the relations.
lemma relations_le_comap {U V : Cᵒᵖ} (f : U ⟶ V) :
    T.relations U ≤ (T.relations V).comap (T.restrict f) := by
  rw [relations, Submodule.span_le]
  rintro _ ⟨⟨p, m⟩, rfl⟩
  rw [relations, SetLike.mem_coe, Submodule.mem_comap]
  apply Submodule.subset_span
  refine ⟨⟨T.P.obj.map f p, (M.obj.map f).hom m⟩, ?_⟩
  simp [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, T.act_map]

/-- The presheaf `U ↦ (M(U) × R[P(U)]) ⧸ ⟨(m, [p] - [p · m])⟩`, whose sheafification is `E_P`. -/
noncomputable def extensionPresheaf : Cᵒᵖ ⥤ ModuleCat.{w} R where
  obj U := ModuleCat.of R (T.Sections U)
  map f := ModuleCat.ofHom ((T.relations _).mapQ (T.relations _) (T.restrict f)
    (T.relations_le_comap f))
  map_id U := by
    apply ModuleCat.hom_ext
    apply Submodule.linearMap_qext
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨m, g⟩ := x
    simp
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply Submodule.linearMap_qext
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨m, g'⟩ := x
    simp [← Finsupp.mapDomain_comp]

-- Restriction in `extensionPresheaf`, on representatives.
lemma extensionPresheaf_map_mk {U V : Cᵒᵖ} (f : U ⟶ V) (x : M.obj.obj U × (T.P.obj.obj U →₀ R)) :
    (T.extensionPresheaf.map f).hom (Submodule.Quotient.mk x : T.Sections U) =
      (Submodule.Quotient.mk (T.restrict f x) : T.Sections V) := rfl

/-- The map `M ⟶ extensionPresheaf`, `m ↦ (m, 0)`. -/
noncomputable def extensionPresheafι : M.obj ⟶ T.extensionPresheaf where
  app U := ModuleCat.ofHom ((T.relations U).mkQ ∘ₗ LinearMap.inl R _ _)
  naturality U V f := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun m ↦ ?_
    change (Submodule.Quotient.mk ((M.obj.map f).hom m, 0) : T.Sections V) =
      (T.extensionPresheaf.map f).hom (Submodule.Quotient.mk (m, 0))
    rw [extensionPresheaf_map_mk, restrict_apply, Finsupp.mapDomain_zero]

-- `extensionPresheafι` on sections.
lemma extensionPresheafι_app (U : Cᵒᵖ) (m : M.obj.obj U) :
    (T.extensionPresheafι.app U).hom m = (Submodule.Quotient.mk (m, 0) : T.Sections U) := rfl

/-- The augmentation `M(U) × R[P(U)] → R`, `(m, [p]) ↦ 1`. -/
noncomputable def augmentation (U : Cᵒᵖ) : (M.obj.obj U × (T.P.obj.obj U →₀ R)) →ₗ[R] R :=
  Finsupp.linearCombination R (fun _ ↦ (1 : R)) ∘ₗ LinearMap.snd R _ _

-- The augmentation is the sum of the coefficients.
@[simp]
lemma augmentation_apply (U : Cᵒᵖ) (m : M.obj.obj U) (g : T.P.obj.obj U →₀ R) :
    T.augmentation U (m, g) = Finsupp.linearCombination R (fun _ ↦ (1 : R)) g := rfl

-- The augmentation kills the relations.
lemma relations_le_ker (U : Cᵒᵖ) : T.relations U ≤ LinearMap.ker (T.augmentation U) := by
  rw [relations, Submodule.span_le]
  rintro _ ⟨⟨p, m⟩, rfl⟩
  simp

/-- The map `extensionPresheaf ⟶ R` to the constant presheaf, induced by the augmentation. -/
noncomputable def extensionPresheafπ :
    T.extensionPresheaf ⟶ (Functor.const Cᵒᵖ).obj (ModuleCat.of R R) where
  app U := ModuleCat.ofHom ((T.relations U).liftQ (T.augmentation U) (T.relations_le_ker U))
  naturality U V f := by
    apply ModuleCat.hom_ext
    apply Submodule.linearMap_qext
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨m, g⟩ := x
    change T.augmentation V (T.restrict f (m, g)) = T.augmentation U (m, g)
    simp [Finsupp.linearCombination_mapDomain, Function.comp_def]

-- `extensionPresheafπ` on representatives.
lemma extensionPresheafπ_app_mk (U : Cᵒᵖ) (x : M.obj.obj U × (T.P.obj.obj U →₀ R)) :
    (T.extensionPresheafπ.app U).hom (Submodule.Quotient.mk x : T.Sections U) =
      T.augmentation U x := rfl

-- The composite `M ⟶ extensionPresheaf ⟶ R` is zero.
lemma extensionPresheafι_π : T.extensionPresheafι ≫ T.extensionPresheafπ = 0 := by
  ext U m
  change (T.extensionPresheafπ.app U).hom ((T.extensionPresheafι.app U).hom m) = 0
  rw [extensionPresheafι_app, extensionPresheafπ_app_mk, augmentation_apply, map_zero]

/-- The presheaf short complex `M ⟶ extensionPresheaf ⟶ R`. -/
noncomputable def extensionPresheafSequence : ShortComplex (Cᵒᵖ ⥤ ModuleCat.{w} R) :=
  ShortComplex.mk T.extensionPresheafι T.extensionPresheafπ T.extensionPresheafι_π

/-- For `p₀ ∈ P(U)`, the element `diff U p₀ q ∈ M(U)` with `p₀ · diff U p₀ q = q`. -/
noncomputable def diff (U : Cᵒᵖ) (p₀ : T.P.obj.obj U) : T.P.obj.obj U → M.obj.obj U :=
  (Equiv.ofBijective _ (T.bijective U p₀)).symm

-- `p₀ · diff U p₀ q = q`.
lemma act_diff (U : Cᵒᵖ) (p₀ q : T.P.obj.obj U) : T.act U p₀ (T.diff U p₀ q) = q :=
  Equiv.ofBijective_apply_symm_apply _ (T.bijective U p₀) q

-- `diff U p₀ (q · m) = diff U p₀ q + m`.
lemma diff_act (U : Cᵒᵖ) (p₀ q : T.P.obj.obj U) (m : M.obj.obj U) :
    T.diff U p₀ (T.act U q m) = T.diff U p₀ q + m := by
  apply (T.bijective U p₀).injective
  rw [act_diff, T.act_add, act_diff]

/-- For `p₀ ∈ P(U)`, the linear map `(m, g) ↦ m + Σ g(q) · diff p₀ q`, which kills the relations
and so splits `M(U) → extensionPresheaf(U)`. -/
noncomputable def retraction (U : Cᵒᵖ) (p₀ : T.P.obj.obj U) :
    (M.obj.obj U × (T.P.obj.obj U →₀ R)) →ₗ[R] M.obj.obj U :=
  LinearMap.fst R _ _ + Finsupp.linearCombination R (T.diff U p₀) ∘ₗ LinearMap.snd R _ _

-- The retraction kills the relations.
lemma relations_le_ker_retraction (U : Cᵒᵖ) (p₀ : T.P.obj.obj U) :
    T.relations U ≤ LinearMap.ker (T.retraction U p₀) := by
  rw [relations, Submodule.span_le]
  rintro _ ⟨⟨p, m⟩, rfl⟩
  simp [retraction, diff_act]

/-- The map `M(U) → extensionPresheaf(U)`, `m ↦ (m, 0)`, is injective. -/
theorem extensionPresheafι_app_injective (U : Cᵒᵖ) :
    Function.Injective (T.extensionPresheafι.app U).hom := by
  intro m m' h
  rw [extensionPresheafι_app, extensionPresheafι_app] at h
  by_cases hP : Nonempty (T.P.obj.obj U)
  · obtain ⟨p₀⟩ := hP
    have := congrArg ((T.relations U).liftQ _ (T.relations_le_ker_retraction U p₀)) h
    simpa [retraction] using this
  · have hrel : T.relations U ≤ LinearMap.ker (LinearMap.fst R _ _) := by
      rw [relations, Submodule.span_le]
      rintro _ ⟨⟨p, _⟩, rfl⟩
      exact absurd ⟨p⟩ hP
    have := congrArg ((T.relations U).liftQ _ hrel) h
    simpa using this

-- In `extensionPresheaf(U)`, with `p₀ ∈ P(U)`: `(0, g) = (Σ g(q) diff p₀ q, (Σ g(q)) [p₀])`.
lemma mk_zero_eq (U : Cᵒᵖ) (p₀ : T.P.obj.obj U) (g : T.P.obj.obj U →₀ R) :
    (Submodule.Quotient.mk (0, g) : T.Sections U) =
      Submodule.Quotient.mk (Finsupp.linearCombination R (T.diff U p₀) g,
        Finsupp.linearCombination R (fun _ ↦ (1 : R)) g • Finsupp.single p₀ 1) := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add g₁ g₂ h₁ h₂ =>
    have e : ((0 : M.obj.obj U), g₁ + g₂) = (0, g₁) + (0, g₂) := by simp
    rw [e, Submodule.Quotient.mk_add, h₁, h₂, ← Submodule.Quotient.mk_add]
    congr 1
    simp [add_smul]
  | single q r =>
    have h0 : (T.diff U p₀ q, Finsupp.single p₀ (1 : R) - Finsupp.single q 1) ∈ T.relations U := by
      rw [relations]
      apply Submodule.subset_span
      exact ⟨⟨p₀, T.diff U p₀ q⟩, by simp [act_diff]⟩
    have hq : (r • T.diff U p₀ q, r • Finsupp.single p₀ (1 : R)) -
        ((0 : M.obj.obj U), Finsupp.single q r) ∈ T.relations U := by
      convert Submodule.smul_mem _ r h0 using 1
      ext <;> simp [smul_sub, Finsupp.smul_single]
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, smul_eq_mul, mul_one]
    exact ((Submodule.Quotient.eq _).mpr hq).symm

-- Exactness of `M(U) → extensionPresheaf(U) → R` in the middle.
lemma extensionPresheaf_exact_app (U : Cᵒᵖ) (x : T.Sections U)
    (hx : (T.extensionPresheafπ.app U).hom x = 0) :
    ∃ m, (T.extensionPresheafι.app U).hom m = x := by
  obtain ⟨⟨m, g⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [extensionPresheafπ_app_mk, augmentation_apply] at hx
  have e : (m, g) = (m, 0) + ((0 : M.obj.obj U), g) := by simp
  by_cases hP : Nonempty (T.P.obj.obj U)
  · obtain ⟨p₀⟩ := hP
    refine ⟨m + Finsupp.linearCombination R (T.diff U p₀) g, ?_⟩
    rw [extensionPresheafι_app, e, Submodule.Quotient.mk_add, T.mk_zero_eq U p₀ g, hx, zero_smul,
      ← Submodule.Quotient.mk_add, Prod.mk_add_mk, add_zero]
  · have hg : g = 0 := Finsupp.ext fun q ↦ absurd ⟨q⟩ hP
    exact ⟨m, by rw [extensionPresheafι_app, hg]⟩

/-- The presheaf sequence `M ⟶ extensionPresheaf ⟶ R` is exact. -/
theorem extensionPresheafSequence_exact : T.extensionPresheafSequence.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology, Functor.isZero_iff]
  intro U
  have : (T.extensionPresheafSequence.map ((evaluation Cᵒᵖ (ModuleCat.{w} R)).obj U)).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    exact fun x hx ↦ T.extensionPresheaf_exact_app U x hx
  change IsZero (((evaluation Cᵒᵖ (ModuleCat.{w} R)).obj U).obj
    T.extensionPresheafSequence.homology)
  exact ((ShortComplex.exact_iff_isZero_homology _).mp this).of_iso
    (ShortComplex.mapHomologyIso _ _).symm

end SheafTorsor

end CategoryTheory
