/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`ZInQKernel/Contrib/TwistDescent/GaloisDescent.lean` (Deicyde/diophantine-z-q,
commit 933d94b977a97380b61b507ddacc3200ffa0bfff):
Copyright 2026 the contributors to Deicyde/diophantine-z-q.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Jack McCarthy
-/

/-
Changes from the source file named above:

* Generalized universes: the source fixes `k k' : Type` and `Scheme.{0}`; here `k k' : Type u`
  and the schemes lie in `Scheme.{u}`, and the private ring lemmas take `k : Type u`,
  `k' : Type v` and `R : Type w`.
* The Galois action is the library's `galoisSchemeOperator X k' σ`, the morphism
  `id_X × Spec σ` of the base change `geometricFibre X k'` of `X : Over (Spec k)`. The hypothesis
  `∀ g, ∃ c, c ≫ q = q ∧ c ≫ s = s ≫ Spec g ∧ c ≫ f = f` of `descend`, for an arbitrary pullback
  square, is now `∀ σ, galoisSchemeOperator X K σ ≫ f = f` on that base change; the two agree
  there, as such a `c` is unique.
* Renamed: `exists_open_gal` to `Scheme.exists_mem_and_ι_comp_eq_comp_specMap_algEquiv`,
  `effectiveEpi_of_isPullback_field` to `effectiveEpi_of_isPullback_specMap_algebraMap`, and
  `descend` to `existsUnique_fst_comp_eq_of_forall_galoisSchemeOperator_comp_eq`, which also
  states uniqueness.
* Made private: `ringHom_eq_of_gen` (as `ringHom_eq_of_adjoin_eq_top`), `exists_gen` (as
  `exists_adjoin_singleton_eq_top`), `prod_eq_zero_of_galois` (as `prod_sub_eq_zero`), `sharp`,
  `sharp_comp_spec` (as `sharp_comp_specMap`), `sharp_comp`, `ext_sharp` (as `ext_of_sharp_eq`)
  and `isUnit_appTop_basicOpen`. Dropped: `spec_field_props`, whose three facts are found by
  instance search, and `epi_of_isPullback_field`, as an effective epimorphism is an epimorphism.
* Added: `comp_eq_comp_of_forall_galoisSchemeOperator_comp_eq` (the kernel-pair step of the
  proof of `descend`), `exists_fst_comp_eq_iff_forall_galoisSchemeOperator_comp_eq`, and the
  statements for morphisms over `k`:
  `existsUnique_pullback_map_left_eq_of_forall_galoisSchemeOperator_comp_eq_comp` and
  `exists_pullback_map_left_eq_iff_forall_galoisSchemeOperator_comp_eq_comp`.
* Dropped the namespace `TwistDescentGD`; module-system header with narrow imports; `=>` became
  `↦`; docstrings rewritten to state every hypothesis; references added.
-/

module

public import MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.EffectiveEpi.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.RingTheory.LocalRing.Basic

/-!
# Galois descent of morphisms of schemes

Let `k'/k` be a finite Galois extension of fields, with Galois group `k' ≃ₐ[k] k'`, and let
`X : Over (Spec k)` be a scheme over `k`. Each `σ` acts on the base change
`geometricFibre X k' = X ×_{Spec k} Spec k'` over `X` by `galoisSchemeOperator X k' σ`, the
morphism `id_X × Spec σ`. This file shows that the morphisms out of the base change that descend
along the projection to `X` are exactly the Galois-invariant ones, and that the morphisms over
`Spec k'` between base changes that come from morphisms over `k` are exactly the
Galois-equivariant ones, with unique descended morphisms in both cases.

## Main results

* `AlgebraicGeometry.existsUnique_fst_comp_eq_of_forall_galoisSchemeOperator_comp_eq`: a morphism
  `f : X_{k'} ⟶ Y` to any scheme `Y` with `galoisSchemeOperator X k' σ ≫ f = f` for all `σ` is
  `pullback.fst ≫ f₀` for a unique `f₀ : X ⟶ Y`;
  `AlgebraicGeometry.exists_fst_comp_eq_iff_forall_galoisSchemeOperator_comp_eq`: these are
  exactly the morphisms that factor through the projection to `X`.
* `AlgebraicGeometry.existsUnique_pullback_map_left_eq_of_forall_galoisSchemeOperator_comp_eq_comp`:
  for schemes `X` and `Y` over `k`, a morphism `X_{k'} ⟶ Y_{k'}` over `Spec k'` that commutes with
  the Galois actions is the base change of a unique morphism `X ⟶ Y` over `k`;
  `AlgebraicGeometry.exists_pullback_map_left_eq_iff_forall_galoisSchemeOperator_comp_eq_comp`:
  these are exactly the base changes.
* `AlgebraicGeometry.Scheme.exists_mem_and_ι_comp_eq_comp_specMap_algEquiv`: two morphisms
  `Z ⟶ Spec k'` that agree over `Spec k` differ, locally on `Z`, by `Spec σ` for some `σ`; this
  is the scheme form of `k' ⊗[k] k' ≅ ∏_σ k'`.
* `AlgebraicGeometry.effectiveEpi_of_isPullback_specMap_algebraMap`: for any field extension
  `k'/k`, finite or not, every base change of `Spec k' ⟶ Spec k` is an effective epimorphism.

No hypothesis such as separatedness, quasi-compactness or finite type is made on the schemes.

## References

* The Stacks project, Section 35.6 (Tag 0CDQ), for the morphisms `f_σ = id_X × Spec(σ)` of
  `X_{k'}` and the identification of `X_{k'} ×_X X_{k'}` with `∐_σ X_{k'}`, and Lemma 35.13.7
  (Tag 023Q): fpqc coverings are universal effective epimorphisms.
* A. Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)*, Exposé VIII,
  Théorème 5.2 and Corollaire 5.3.
-/

@[expose] public section

open CategoryTheory Limits Polynomial

universe u v w

section Ring

/-- Two ring maps out of `k'` that agree on `k` and on a generator of `k'` over `k` agree. -/
private theorem ringHom_eq_of_adjoin_eq_top {k : Type u} {k' : Type v} [Field k] [Field k']
    [Algebra k k'] {R : Type w} [CommRing R] (θ : k') (hθ : Algebra.adjoin k {θ} = ⊤)
    (φ₁ φ₂ : k' →+* R) (hk : φ₁.comp (algebraMap k k') = φ₂.comp (algebraMap k k'))
    (h : φ₁ θ = φ₂ θ) : φ₁ = φ₂ := by
  ext x
  have hx : x ∈ Algebra.adjoin k {θ} := hθ ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact h
  | algebraMap r => exact congrArg (fun f ↦ f r) hk
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

/-- A finite separable extension is generated by one element as an algebra. -/
private theorem exists_adjoin_singleton_eq_top {k : Type u} {k' : Type v} [Field k] [Field k']
    [Algebra k k'] [FiniteDimensional k k'] [Algebra.IsSeparable k k'] :
    ∃ θ : k', Algebra.adjoin k {θ} = ⊤ := by
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element k k'
  refine ⟨θ, ?_⟩
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic θ), hθ, IntermediateField.top_toSubalgebra]

/-- For ring maps `φ ψ : k' →+* R` that agree on `k`, with `k'/k` finite Galois,
`∏_{σ ∈ Gal(k'/k)} (ψ θ - φ (σ θ)) = 0`. -/
private theorem prod_sub_eq_zero {k : Type u} {k' : Type v} [Field k] [Field k'] [Algebra k k']
    [FiniteDimensional k k'] [IsGalois k k'] {R : Type w} [CommRing R]
    (φ ψ : k' →+* R) (hk : φ.comp (algebraMap k k') = ψ.comp (algebraMap k k')) (θ : k') :
    ∏ σ : (k' ≃ₐ[k] k'), (ψ θ - φ (σ θ)) = 0 := by
  obtain ⟨P, hP1, -, -⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Algebra.IsInvariant.charpoly_mem_lifts k k' (k' ≃ₐ[k] k') θ)
    (MulSemiringAction.monic_charpoly (k' ≃ₐ[k] k') θ)
  have h0 : (P.map (algebraMap k k')).eval θ = 0 := by
    rw [hP1, MulSemiringAction.eval_charpoly]
  have key := congrArg (fun Q ↦ (Q.map φ).eval (ψ θ)) hP1
  rw [Polynomial.map_map, hk, ← Polynomial.map_map, Polynomial.eval_map,
    Polynomial.eval₂_at_apply, h0, map_zero, MulSemiringAction.charpoly_eq,
    Polynomial.map_prod, Polynomial.eval_prod] at key
  rw [key]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  simp [AlgEquiv.smul_def]

end Ring

namespace AlgebraicGeometry

section Sharp

/-- The ring map `R → Γ(Z, ⊤)` of a morphism `f : Z ⟶ Spec R`. -/
private noncomputable def sharp {Z : Scheme.{u}} {R : CommRingCat.{u}} (f : Z ⟶ Spec R) :
    R →+* Γ(Z, ⊤) :=
  ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom

private theorem sharp_comp_specMap {Z : Scheme.{u}} {R S : CommRingCat.{u}} (f : Z ⟶ Spec S)
    (φ : R ⟶ S) : sharp (f ≫ Spec.map φ) = (sharp f).comp φ.hom := by
  unfold sharp
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
    Category.assoc]
  rfl

private theorem sharp_comp {W Z : Scheme.{u}} {R : CommRingCat.{u}} (i : W ⟶ Z)
    (f : Z ⟶ Spec R) : sharp (i ≫ f) = i.appTop.hom.comp (sharp f) := by
  unfold sharp
  rw [Scheme.Hom.comp_appTop]
  rfl

private theorem ext_of_sharp_eq {Z : Scheme.{u}} {R : CommRingCat.{u}} {f g : Z ⟶ Spec R}
    (h : sharp f = sharp g) : f = g := by
  apply ext_of_isAffine
  have h' : (Scheme.ΓSpecIso R).inv ≫ f.appTop = (Scheme.ΓSpecIso R).inv ≫ g.appTop :=
    CommRingCat.hom_ext h
  simpa using congrArg ((Scheme.ΓSpecIso R).hom ≫ ·) h'

/-- The restriction of `F` to the open subscheme `D(F)` is a unit. -/
private theorem isUnit_appTop_basicOpen {Z : Scheme.{u}} (F : Γ(Z, ⊤)) :
    IsUnit ((Z.basicOpen F).ι.appTop.hom F) := by
  have h1 := RingedSpace.isUnit_res_basicOpen Z.toRingedSpace F
  have hle : ((Z.basicOpen F).ι ''ᵁ ⊤ : TopologicalSpace.Opens Z) ≤
      Z.toRingedSpace.basicOpen F := by
    rw [Scheme.Opens.ι_image_top]; rfl
  have h2 := h1.map (Z.toRingedSpace.presheaf.map
    (@homOfLE (TopologicalSpace.Opens Z) _ _ _ hle).op).hom
  rw [← CommRingCat.comp_apply, ← Functor.map_comp] at h2
  rw [Scheme.Opens.ι_appTop]
  exact h2

end Sharp

variable {k k' : Type u} [Field k] [Field k'] [Algebra k k']

/-- **Two morphisms to `Spec k'` that agree over `Spec k` differ locally by a Galois
automorphism.** Let `k'/k` be a finite Galois extension of fields, let `Z` be a scheme, and let
`f g : Z ⟶ Spec k'` agree after composition with `Spec k' ⟶ Spec k`. Then every point `z` of `Z`
has an open neighbourhood `U` on which `g = f ≫ Spec σ` for some `σ ∈ Gal(k'/k)`. This is the
scheme form of `k' ⊗[k] k' ≅ ∏_σ k'`. No hypothesis is made on `Z`. -/
theorem Scheme.exists_mem_and_ι_comp_eq_comp_specMap_algEquiv [FiniteDimensional k k']
    [IsGalois k k'] {Z : Scheme.{u}} (f g : Z ⟶ Spec (CommRingCat.of k'))
    (h : f ≫ Spec.map (CommRingCat.ofHom (algebraMap k k')) =
      g ≫ Spec.map (CommRingCat.ofHom (algebraMap k k')))
    (z : Z) : ∃ (U : Z.Opens) (σ : k' ≃ₐ[k] k'), z ∈ U ∧
      U.ι ≫ g = U.ι ≫ f ≫ Spec.map (CommRingCat.ofHom (σ : k' →+* k')) := by
  classical
  obtain ⟨θ, hgen⟩ := exists_adjoin_singleton_eq_top (k := k) (k' := k')
  set φ := sharp f
  set ψ := sharp g
  have hk : φ.comp (algebraMap k k') = ψ.comp (algebraMap k k') := by
    have := congrArg sharp h
    rwa [sharp_comp_specMap, sharp_comp_specMap] at this
  let F : (k' ≃ₐ[k] k') → Γ(Z, ⊤) := fun σ ↦ ψ θ - φ (σ θ)
  have hprod : ∏ σ, F σ = 0 := prod_sub_eq_zero φ ψ hk θ
  let germ := (Z.presheaf.germ ⊤ z trivial).hom
  have hex : ∃ σ, ¬ IsUnit (germ (F σ)) := by
    by_contra hall
    push Not at hall
    have hu : IsUnit (germ (∏ σ, F σ)) := by
      rw [map_prod]
      exact Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one fun σ _ ↦ hall σ
    rw [hprod, map_zero] at hu
    exact not_isUnit_zero hu
  obtain ⟨σ, hσ⟩ := hex
  have hne : ∀ τ, τ ≠ σ → σ θ - τ θ ≠ 0 := by
    intro τ hτσ hzero
    apply hτσ
    have : (σ : k' →+* k') = (τ : k' →+* k') :=
      ringHom_eq_of_adjoin_eq_top θ hgen _ _ (by ext r; simp) (sub_eq_zero.mp hzero)
    exact AlgEquiv.ext fun x ↦ (congrArg (fun χ : k' →+* k' ↦ χ x) this).symm
  have hunit : ∀ τ, τ ≠ σ → IsUnit (germ (F τ)) := by
    intro τ hτσ
    have e : F τ = F σ + φ (σ θ - τ θ) := by
      simp only [F, map_sub]; ring
    have hb : IsUnit (germ (φ (σ θ - τ θ))) :=
      ((IsUnit.mk0 _ (hne τ hτσ)).map φ).map germ
    have hsum : germ (F τ) + -germ (F σ) = germ (φ (σ θ - τ θ)) := by
      rw [e, map_add]; ring
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add (hsum ▸ hb) with h1 | h1
    · exact h1
    · exact absurd (IsUnit.neg_iff _ |>.mp h1) hσ
  let G : Γ(Z, ⊤) := ∏ τ ∈ Finset.univ.erase σ, F τ
  have hG : IsUnit (germ G) := by
    simp only [G, map_prod]
    exact Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one
      fun τ hτ ↦ hunit τ (Finset.ne_of_mem_erase hτ)
  refine ⟨Z.basicOpen G, σ, (Z.mem_basicOpen_top G z).mpr hG, ?_⟩
  set ρ := (Z.basicOpen G).ι.appTop.hom
  have hρG : IsUnit (ρ G) := isUnit_appTop_basicOpen G
  have hFσ : ρ (F σ) = 0 := by
    have : ρ (F σ) * ρ G = 0 := by
      rw [← map_mul, Finset.mul_prod_erase _ _ (Finset.mem_univ σ), hprod, map_zero]
    exact hρG.mul_left_eq_zero.mp this
  apply ext_of_sharp_eq
  rw [sharp_comp, sharp_comp, sharp_comp_specMap]
  apply ringHom_eq_of_adjoin_eq_top θ hgen
  · ext r
    have := congrArg (fun χ : k →+* Γ(Z, ⊤) ↦ ρ (χ r)) hk
    change ρ (φ (algebraMap k k' r)) = ρ (ψ (algebraMap k k' r)) at this
    change ρ (ψ (algebraMap k k' r)) = ρ (φ (σ (algebraMap k k' r)))
    rw [σ.commutes]
    exact this.symm
  · change ρ (ψ θ) = ρ (φ (σ θ))
    have := hFσ
    simp only [F, map_sub, sub_eq_zero] at this
    exact this

/-- **Base changes of `Spec k' ⟶ Spec k` are effective epimorphisms.** Let `k'/k` be any field
extension, not necessarily finite, separable or normal, and let `X'`, with `q : X' ⟶ X` and
`s : X' ⟶ Spec k'`, be a base change of a scheme `p : X ⟶ Spec k` along `Spec k' ⟶ Spec k`,
given by any pullback square `hpb`. Then `q` is an effective epimorphism, being flat, surjective
and quasi-compact. No hypothesis is made on `X`. -/
theorem effectiveEpi_of_isPullback_specMap_algebraMap {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : X' ⟶ X} {s : X' ⟶ Spec (CommRingCat.of k')}
    (hpb : IsPullback q s p (Spec.map (CommRingCat.ofHom (algebraMap k k')))) :
    EffectiveEpi q := by
  have : Flat q := MorphismProperty.of_isPullback (P := @Flat) hpb.flip inferInstance
  have : Surjective q := MorphismProperty.of_isPullback (P := @Surjective) hpb.flip inferInstance
  have : QuasiCompact q :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) hpb.flip inferInstance
  infer_instance

open MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators

section Descent

variable {X : Over (Spec (CommRingCat.of k))}

/-- **Galois-invariant morphisms coequalize the kernel pair.** Let `k'/k` be a finite Galois
extension, `X` a scheme over `k`, and `Y` any scheme. If `f : X_{k'} ⟶ Y` satisfies
`galoisSchemeOperator X k' σ ≫ f = f` for every `σ ∈ Gal(k'/k)`, then `a ≫ f = b ≫ f` for all
morphisms `a b : Z ⟶ X_{k'}` from any scheme `Z` that agree after the projection
`X_{k'} ⟶ X`. -/
theorem comp_eq_comp_of_forall_galoisSchemeOperator_comp_eq [FiniteDimensional k k']
    [IsGalois k k'] {Y : Scheme.{u}} {f : geometricFibre X k' ⟶ Y}
    (hf : ∀ σ : k' ≃ₐ[k] k', galoisSchemeOperator X k' σ ≫ f = f) {Z : Scheme.{u}}
    (a b : Z ⟶ geometricFibre X k')
    (hab : a ≫ pullback.fst X.hom (fieldMap k k') = b ≫ pullback.fst X.hom (fieldMap k k')) :
    a ≫ f = b ≫ f := by
  apply Scheme.hom_ext_of_forall
  intro z
  have hw : (a ≫ pullback.snd X.hom (fieldMap k k')) ≫ fieldMap k k' =
      (b ≫ pullback.snd X.hom (fieldMap k k')) ≫ fieldMap k k' := by
    rw [Category.assoc, Category.assoc, ← pullback.condition, reassoc_of% hab]
  obtain ⟨U, σ, hz, hU⟩ :=
    Scheme.exists_mem_and_ι_comp_eq_comp_specMap_algEquiv _ _ hw z
  refine ⟨U, hz, ?_⟩
  have hb : U.ι ≫ b = U.ι ≫ a ≫ galoisSchemeOperator X k' σ := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, Category.assoc, galoisSchemeOperator_fst, hab]
    · rw [Category.assoc, Category.assoc, Category.assoc, galoisSchemeOperator_snd, hU]
      simp only [Category.assoc]
      rfl
  rw [← Category.assoc U.ι b, hb, Category.assoc, Category.assoc, hf]

/-- **Galois descent of morphisms.** Let `k'/k` be a finite Galois extension, `X` a scheme over
`k`, and `Y` any scheme. A morphism `f : X_{k'} ⟶ Y` from the base change
`X_{k'} = geometricFibre X k'` with `galoisSchemeOperator X k' σ ≫ f = f` for every
`σ ∈ Gal(k'/k)` is `pullback.fst ≫ f₀` for a unique morphism `f₀ : X ⟶ Y`, where `pullback.fst`
is the projection `X_{k'} ⟶ X`. No hypothesis such as separatedness or quasi-compactness is
made on `X` or `Y`. -/
theorem existsUnique_fst_comp_eq_of_forall_galoisSchemeOperator_comp_eq [FiniteDimensional k k']
    [IsGalois k k'] {Y : Scheme.{u}} (f : geometricFibre X k' ⟶ Y)
    (hf : ∀ σ : k' ≃ₐ[k] k', galoisSchemeOperator X k' σ ≫ f = f) :
    ∃! f₀ : X.left ⟶ Y, pullback.fst X.hom (fieldMap k k') ≫ f₀ = f := by
  have := effectiveEpi_of_isPullback_specMap_algebraMap (IsPullback.of_hasPullback X.hom
    (fieldMap k k'))
  refine ⟨EffectiveEpi.desc _ f fun a b hab ↦
    comp_eq_comp_of_forall_galoisSchemeOperator_comp_eq hf a b hab,
    EffectiveEpi.fac _ f _, fun f₀ hf₀ ↦ ?_⟩
  exact (cancel_epi (pullback.fst X.hom (fieldMap k k'))).mp
    (hf₀.trans (EffectiveEpi.fac _ f _).symm)

/-- **Which morphisms descend.** Let `k'/k` be a finite Galois extension, `X` a scheme over `k`,
and `Y` any scheme. A morphism `f : X_{k'} ⟶ Y` from the base change `geometricFibre X k'`
factors through the projection `pullback.fst : X_{k'} ⟶ X` if and only if
`galoisSchemeOperator X k' σ ≫ f = f` for every `σ ∈ Gal(k'/k)`. -/
theorem exists_fst_comp_eq_iff_forall_galoisSchemeOperator_comp_eq [FiniteDimensional k k']
    [IsGalois k k'] {Y : Scheme.{u}} (f : geometricFibre X k' ⟶ Y) :
    (∃ f₀ : X.left ⟶ Y, pullback.fst X.hom (fieldMap k k') ≫ f₀ = f) ↔
      ∀ σ : k' ≃ₐ[k] k', galoisSchemeOperator X k' σ ≫ f = f := by
  refine ⟨?_, fun hf ↦
    (existsUnique_fst_comp_eq_of_forall_galoisSchemeOperator_comp_eq f hf).exists⟩
  rintro ⟨f₀, rfl⟩ σ
  rw [galoisSchemeOperator_fst_assoc]

variable {Y : Over (Spec (CommRingCat.of k))}

/-- **Galois descent of morphisms over `k`.** Let `k'/k` be a finite Galois extension and let `X`
and `Y` be schemes over `k`. Let `f' : X_{k'} ⟶ Y_{k'}` be a morphism between their base changes
that lies over `Spec k'` (`f' ≫ pullback.snd = pullback.snd`) and satisfies
`galoisSchemeOperator X k' σ ≫ f' = f' ≫ galoisSchemeOperator Y k' σ` for every
`σ ∈ Gal(k'/k)`. Then `f'` is the base change of a unique morphism `f : X ⟶ Y` over `k`. No
hypothesis such as separatedness or quasi-compactness is made on `X` or `Y`. -/
theorem existsUnique_pullback_map_left_eq_of_forall_galoisSchemeOperator_comp_eq_comp
    [FiniteDimensional k k'] [IsGalois k k'] (f' : geometricFibre X k' ⟶ geometricFibre Y k')
    (hs : f' ≫ pullback.snd Y.hom (fieldMap k k') = pullback.snd X.hom (fieldMap k k'))
    (hf' : ∀ σ : k' ≃ₐ[k] k',
      galoisSchemeOperator X k' σ ≫ f' = f' ≫ galoisSchemeOperator Y k' σ) :
    ∃! f : X ⟶ Y, ((Over.pullback (fieldMap k k')).map f).left = f' := by
  have hinv : ∀ σ : k' ≃ₐ[k] k',
      galoisSchemeOperator X k' σ ≫ f' ≫ pullback.fst Y.hom (fieldMap k k') =
        f' ≫ pullback.fst Y.hom (fieldMap k k') := fun σ ↦ by
    rw [reassoc_of% hf' σ, galoisSchemeOperator_fst]
  obtain ⟨f₀, hf₀, huniq⟩ :=
    existsUnique_fst_comp_eq_of_forall_galoisSchemeOperator_comp_eq _ hinv
  have := effectiveEpi_of_isPullback_specMap_algebraMap (IsPullback.of_hasPullback X.hom
    (fieldMap k k'))
  have hw : f₀ ≫ Y.hom = X.hom := by
    refine (cancel_epi (pullback.fst X.hom (fieldMap k k'))).mp ?_
    rw [reassoc_of% hf₀]
    simp only [pullback.condition, reassoc_of% hs]
  have hmap : ∀ g : X ⟶ Y, ((Over.pullback (fieldMap k k')).map g).left ≫
      pullback.fst Y.hom (fieldMap k k') = pullback.fst X.hom (fieldMap k k') ≫ g.left := by
    intro g
    simp [Over.pullback_map_left]
  refine ⟨Over.homMk f₀ hw, ?_, fun g hg ↦ ?_⟩
  · apply pullback.hom_ext
    · rw [hmap]
      exact hf₀
    · simp [Over.pullback_map_left, hs]
  · ext
    refine huniq _ ?_
    change pullback.fst X.hom (fieldMap k k') ≫ g.left = f' ≫ pullback.fst Y.hom (fieldMap k k')
    rw [← hmap, show ((Over.pullback (fieldMap k k')).map g).left = f' from hg]

/-- **Which morphisms over `k'` descend.** Let `k'/k` be a finite Galois extension and let `X` and
`Y` be schemes over `k`. A morphism `f' : X_{k'} ⟶ Y_{k'}` between their base changes that lies
over `Spec k'` (`f' ≫ pullback.snd = pullback.snd`) is the base change of a morphism `X ⟶ Y`
over `k` if and only if `galoisSchemeOperator X k' σ ≫ f' = f' ≫ galoisSchemeOperator Y k' σ`
for every `σ ∈ Gal(k'/k)`. -/
theorem exists_pullback_map_left_eq_iff_forall_galoisSchemeOperator_comp_eq_comp
    [FiniteDimensional k k'] [IsGalois k k'] (f' : geometricFibre X k' ⟶ geometricFibre Y k')
    (hs : f' ≫ pullback.snd Y.hom (fieldMap k k') = pullback.snd X.hom (fieldMap k k')) :
    (∃ f : X ⟶ Y, ((Over.pullback (fieldMap k k')).map f).left = f') ↔
      ∀ σ : k' ≃ₐ[k] k',
        galoisSchemeOperator X k' σ ≫ f' = f' ≫ galoisSchemeOperator Y k' σ := by
  refine ⟨?_, fun hf' ↦
    (existsUnique_pullback_map_left_eq_of_forall_galoisSchemeOperator_comp_eq_comp f' hs
      hf').exists⟩
  rintro ⟨f, rfl⟩ σ
  apply pullback.hom_ext <;> simp [Over.pullback_map_left]

end Descent

end AlgebraicGeometry
