/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Modules.KaehlerDifferentialSpec
public import MathlibExt.AlgebraicGeometry.Modules.KaehlerDifferentialRestrict
public import MathlibExt.AlgebraicGeometry.Modules.LocallyFreeOfRank
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.RingHom.Unramified
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-!
# The sheaf of relative differentials of a smooth morphism is locally free

* `KaehlerDifferential.linearEquivOfFormallyUnramified`: for `R → S → A` with `S` formally
  unramified over `R`, the Kähler differentials `Ω[A⁄R]` and `Ω[A⁄S]` agree;
* `AlgebraicGeometry.formallyUnramified_presheaf_map_of_isAffineOpen`: the restriction from the
  global sections of an affine scheme to an affine open is formally unramified;
* `AlgebraicGeometry.Scheme.Hom.isVectorBundle_kaehler`: for `f : X ⟶ Spec R` smooth of relative
  dimension `n`, the sheaf of relative differentials `f.kaehler` is locally free of rank `n`
  (`IsVectorBundle`).

Around every point, `f` is standard smooth of relative dimension `n` on an affine open `V` over an
affine open `U` of `Spec R`. Since `Γ(Spec R, U)` is formally unramified over `R`, the module
`Ω[Γ(X, V)⁄R]` is `Ω[Γ(X, V)⁄Γ(Spec R, U)]`, free of rank `n`. The restriction of `f.kaehler` to
`V` is the sheaf of differentials of `V ≅ Spec Γ(X, V)` over `R`
(`Scheme.Hom.kaehlerRestrictIso`, `Scheme.Hom.kaehlerIsoOfIso`), which is free on that basis
(`Scheme.kaehlerSpecIsoFree`).

Reference: the Stacks project, Morphisms of Schemes, Lemma 29.35.12 (Tag 02G1).
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

open MathlibExt.AlgebraicGeometry.CurveVectorBundles (IsVectorBundle trivialBundle)

/-- Restriction from the global sections of an affine scheme to an affine open is formally
unramified. (The proof deduces this from the étaleness of the open immersion `U.ι`; this lemma
states only formal unramifiedness.) -/
lemma formallyUnramified_presheaf_map_of_isAffineOpen {Y : Scheme.{u}} [IsAffine Y]
    {U : Y.Opens} (hU : IsAffineOpen U) :
    (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.FormallyUnramified := by
  have : IsAffine U := hU
  have h : (U.ι.appLE ⊤ ⊤ (by simp)).hom.Etale := HasRingHomProperty.appLE @Etale U.ι
    inferInstance ⟨⊤, isAffineOpen_top Y⟩ ⟨⊤, isAffineOpen_top U⟩ (by simp)
  erw [Scheme.Opens.ι_appLE U ⊤ ⊤] at h
  have hW : U.ι ''ᵁ ⊤ = U := by simp
  have heq : Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op =
      Y.presheaf.map (homOfLE (le_top : U.ι ''ᵁ ⊤ ≤ ⊤)).op ≫
        Y.presheaf.map (eqToHom hW.symm).op := by
    rw [← Functor.map_comp]; rfl
  rw [heq, CommRingCat.hom_comp]
  have h' : (Y.presheaf.map (homOfLE (le_top : U.ι ''ᵁ ⊤ ≤ ⊤)).op).hom.FormallyUnramified := by
    let _ := (Y.presheaf.map (homOfLE (le_top : U.ι ''ᵁ ⊤ ≤ ⊤)).op).hom.toAlgebra
    have : Algebra.Etale Γ(Y, ⊤) Γ(Y, U.ι ''ᵁ ⊤) := h
    exact inferInstanceAs (Algebra.FormallyUnramified Γ(Y, ⊤) Γ(Y, U.ι ''ᵁ ⊤))
  exact RingHom.FormallyUnramified.stableUnderComposition _ _ h'
    (RingHom.FormallyUnramified.of_surjective
      (ConcreteCategory.bijective_of_isIso (Y.presheaf.map (eqToHom hW.symm).op)).2)

end AlgebraicGeometry

namespace KaehlerDifferential

/-- If `S` is formally unramified over `R`, then for an `S`-algebra `A`, viewed as an `R`-algebra
through `S`, the Kähler differentials of `A` over `R` and over `S` agree. -/
noncomputable def linearEquivOfFormallyUnramified (R S A : Type*) [CommRing R] [CommRing S]
    [CommRing A] [Algebra R S] [Algebra S A] [Algebra R A] [IsScalarTower R S A]
    [Algebra.FormallyUnramified R S] : Ω[A⁄R] ≃ₗ[A] Ω[A⁄S] :=
  LinearEquiv.ofBijective (KaehlerDifferential.map R S A A) ⟨fun x y hxy ↦ by
    rw [← sub_eq_zero, ← map_sub] at hxy
    obtain ⟨z, hz⟩ := (KaehlerDifferential.exact_mapBaseChange_map R S A _).mp hxy
    rw [← sub_eq_zero, ← hz, Subsingleton.elim z 0, map_zero],
    KaehlerDifferential.map_surjective R S A⟩

end KaehlerDifferential

namespace AlgebraicGeometry

open MathlibExt.AlgebraicGeometry.CurveVectorBundles (IsVectorBundle trivialBundle)

variable {R : Type u} [CommRing R] {X : Scheme.{u}}

/-- On an open `V` of `X` with `Γ(X, V)` nontrivial, where `f : X ⟶ Spec R` is standard smooth of
relative dimension `n` over an affine open `U` of `Spec R`, the Kähler differentials of `Γ(X, V)`
over `R` have a basis indexed by a type of cardinality `n`. -/
lemma exists_basis_kaehlerDifferential_appLE (f : X ⟶ Spec (.of R)) {n : ℕ}
    {U : (Spec (.of R)).Opens}
    (hU : IsAffineOpen U) {V : X.Opens} (e : V ≤ f ⁻¹ᵁ U) [Nontrivial Γ(X, V)]
    (h : (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension n) :
    ∃ (ι : Type u), Cardinal.mk ι = n ∧ Nonempty (Module.Basis ι Γ(X, V)
      (CommRingCat.KaehlerDifferential ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ V le_top))) := by
  let ψ : CommRingCat.of R ⟶ Γ(Spec (.of R), U) :=
    (Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).presheaf.map (homOfLE le_top).op
  let _ : Algebra R Γ(Spec (.of R), U) := ψ.hom.toAlgebra
  let _ : Algebra Γ(Spec (.of R), U) Γ(X, V) := (f.appLE U V e).hom.toAlgebra
  let _ : Algebra R Γ(X, V) := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ V le_top).hom.toAlgebra
  have : IsScalarTower R Γ(Spec (.of R), U) Γ(X, V) := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change _ = (ψ ≫ f.appLE U V e).hom r
    rw [Category.assoc, Scheme.Hom.map_appLE]
    rfl
  have : Algebra.FormallyUnramified R Γ(Spec (.of R), U) :=
    RingHom.FormallyUnramified.stableUnderComposition _ _
      (RingHom.FormallyUnramified.of_surjective
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).2)
      (formallyUnramified_presheaf_map_of_isAffineOpen hU)
  have : Algebra.IsStandardSmoothOfRelativeDimension n Γ(Spec (.of R), U) Γ(X, V) := h
  have : Algebra.IsStandardSmooth Γ(Spec (.of R), U) Γ(X, V) :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  let b := Module.Free.chooseBasis Γ(X, V) Ω[Γ(X, V)⁄Γ(Spec (.of R), U)]
  exact ⟨_, b.mk_eq_rank''.trans
    (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n),
    ⟨b.map (KaehlerDifferential.linearEquivOfFormallyUnramified R Γ(Spec (.of R), U)
      Γ(X, V)).symm⟩⟩

/-- On an affine open `V`, a morphism `f : X ⟶ Spec R` is `Spec` of `R → Γ(X, V)` under
`V ≅ Spec Γ(X, V)`. -/
lemma IsAffineOpen.isoSpec_hom_SpecMap_eq {V : X.Opens} (hV : IsAffineOpen V)
    (f : X ⟶ Spec (.of R)) :
    hV.isoSpec.hom ≫ Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ V le_top) = V.ι ≫ f := by
  rw [← cancel_epi hV.isoSpec.inv, Iso.inv_hom_id_assoc, ← Category.assoc,
    IsAffineOpen.isoSpec_inv_ι, ← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hV
      le_top, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]

/-- **The sheaf of relative differentials of a smooth morphism is locally free.** For a morphism
`f : X ⟶ Spec R` that is smooth of relative dimension `n`, the sheaf of relative Kähler
differentials `f.kaehler` is locally free of rank `n`. -/
theorem Scheme.Hom.isVectorBundle_kaehler (f : X ⟶ Spec (.of R)) (n : ℕ)
    [SmoothOfRelativeDimension n f] : IsVectorBundle f.kaehler n := by
  intro x
  obtain ⟨U, hU, V, hV, hxV, e, h⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := f) x
  have : Nontrivial Γ(X, V) := (X.presheaf.germ V x hxV).hom.domain_nontrivial
  obtain ⟨ι, hι, ⟨b⟩⟩ := exists_basis_kaehlerDifferential_appLE f hU e h
  obtain ⟨eι⟩ := Cardinal.mk_eq_nat_iff.mp hι
  let φ := (Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ V le_top
  refine ⟨V, hxV, ⟨?_⟩⟩
  have : (SheafOfModules.pushforward
      (Scheme.Hom.toRingCatSheafHom hV.isoSpec.hom)).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction hV.isoSpec.hom).isRightAdjoint
  exact ((Scheme.Modules.restrictFunctorIsoPullback V.ι).app f.kaehler).symm ≪≫
    f.kaehlerRestrictIso V.ι ≪≫ Scheme.Hom.kaehlerCongr (hV.isoSpec_hom_SpecMap_eq f).symm ≪≫
    Scheme.Hom.kaehlerIsoOfIso (Spec.map φ) hV.isoSpec ≪≫
    (Scheme.Modules.restrictFunctor hV.isoSpec.hom).mapIso (Scheme.kaehlerSpecIsoFree φ b) ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback hV.isoSpec.hom).app _ ≪≫
    SheafOfModules.pullbackObjFreeIso _ ι ≪≫
    Sigma.whiskerEquiv (f := fun _ : ι ↦ SheafOfModules.unit (V : Scheme).ringCatSheaf)
      (g := fun _ : ULift.{u} (Fin n) ↦ SheafOfModules.unit (V : Scheme).ringCatSheaf)
      (eι.trans Equiv.ulift.symm) (fun _ ↦ Iso.refl _) ≪≫
    Scheme.Modules.freeIsoTrivialBundle V n

end AlgebraicGeometry
