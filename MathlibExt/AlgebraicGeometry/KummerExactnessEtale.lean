/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients
import MathlibExt.RingTheory.AdjoinRootPowSubSurjective
import MathlibExt.RingTheory.Etale.AdjoinRootPowSub
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Elementwise

/-!
# Exactness of the Kummer sequence on the small étale site

For a scheme `X` and an integer `l` invertible on `X`, the Kummer sequence
`0 → μ_l → 𝔾_m → 𝔾_m → 0` of sheaves of abelian groups on the small étale site of `X`
(`kummerSequence`) is short exact (`kummerExactness_of_isUnit`), in the category of sheaves with
Mathlib's abelian structure. The only nontrivial point is that the `l`-th power map of `𝔾_m` is an
epimorphism. It is locally surjective (`isLocallySurjective_powerMap`): over an affine chart
`Spec A` of an étale `X`-scheme, a unit `b` of `A` becomes an `l`-th power on
`Spec A[T]/(Tˡ - b)`, which is étale over `A` (`AdjoinRoot.etale_and_finite_X_pow_sub_C_of_isUnit`)
and maps onto `Spec A` (`AdjoinRoot.comap_surjective_X_pow_sub_C`).

## Main results

* `MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients.kummerExactness_of_isUnit`.

## References

* [The Stacks project authors, *The Stacks Project* (Tag 03PL)][stacks-project] and its proof.
-/

@[expose] public section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open Polynomial

-- The map on global sections of `Spec` of a ring map is the ring map itself.
theorem AlgebraicGeometry.Spec_map_appTop_apply {R S : CommRingCat} (φ : R ⟶ S)
    (x : Γ(Spec R, ⊤)) :
    (Spec.map φ).appTop x = (Scheme.ΓSpecIso S).inv (φ ((Scheme.ΓSpecIso R).hom x)) := by
  have h2 : (Scheme.ΓSpecIso S).hom ((Spec.map φ).appTop x) = φ ((Scheme.ΓSpecIso R).hom x) := by
    rw [← ConcreteCategory.comp_apply, Scheme.ΓSpecIso_naturality φ, ConcreteCategory.comp_apply]
  rw [← h2, Iso.hom_inv_id_apply]

namespace MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients

attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

variable (X : Scheme.{0}) (G : MultiplicativeNormalization X)

-- On units over an étale `X`-scheme, the power map of `𝔾_m` is the `l`-th power.
theorem powerMap_app_apply (l : ℕ) (W : X.Etale) (a : (Γ(W.left, ⊤))ˣ) :
    (powerMap X G l).hom.app (op W) (ULift.up (Additive.ofMul a)) =
      ULift.up (Additive.ofMul (a ^ l)) := by
  simp only [powerMap]
  rfl

-- The restriction maps of `𝔾_m` are the maps of units induced by the maps on global sections.
theorem multiplicativePresheaf_map_apply {V W : X.Etale} (f : V ⟶ W) (a : (Γ(W.left, ⊤))ˣ) :
    (multiplicativePresheaf X).map f.op (ULift.up (Additive.ofMul a)) =
      ULift.up (Additive.ofMul (Units.map f.left.appTop.hom.toMonoidHom a)) :=
  rfl

/-- **The `l`-th power map of `𝔾_m` is locally surjective on the small étale site** when `l` is
invertible on `X`: every unit of an étale `X`-scheme `W` is, étale locally on `W`, an `l`-th power.
The covering is made of the étale schemes `Spec A[T]/(Tˡ - b)` over the affine charts `Spec A` of
`W`, where `b` is the unit on the chart. -/
theorem isLocallySurjective_powerMap {l : ℕ} (hl : IsUnit (l : Γ(X, ⊤))) :
    Sheaf.IsLocallySurjective (powerMap X G l) := by
  refine ⟨fun {W} s => ?_⟩
  rcases eq_or_ne l 0 with rfl | hl0
  · -- for `l = 0` the scheme `X` has only the zero ring of global sections
    have h01 : (0 : Γ(X, ⊤)) = 1 := isUnit_zero_iff.mp (by simpa using hl)
    have : Subsingleton Γ(X, ⊤) := subsingleton_of_zero_eq_one h01
    refine X.smallEtaleTopology.superset_covering (fun V g _ => ?_)
      (X.smallEtaleTopology.top_mem W)
    have hV : (0 : Γ(V.left, ⊤)) = 1 := by
      have := congrArg V.hom.appTop.hom h01
      rwa [map_zero, map_one] at this
    have : Subsingleton Γ(V.left, ⊤) := subsingleton_of_zero_eq_one hV
    have hsub : ∀ p q : ULift.{1} (Additive (Γ(V.left, ⊤))ˣ), p = q := by
      rintro ⟨p⟩ ⟨q⟩
      congr 1
      apply Additive.toMul.injective
      apply Units.ext
      exact Subsingleton.elim _ _
    exact ⟨ULift.up (Additive.ofMul (1 : (Γ(V.left, ⊤))ˣ)), hsub _ _⟩
  let a : (Γ(W.left, ⊤))ˣ := Additive.toMul s.down
  let 𝒰 := W.left.affineOpenCover
  -- the unit on the chart `Spec (𝒰.X j)`, as an element of the ring
  let b : ∀ j, 𝒰.X j := fun j => (Scheme.ΓSpecIso (𝒰.X j)).hom ((𝒰.f j).appTop a.val)
  have hb : ∀ j, IsUnit (b j) := fun j =>
    (a.isUnit.map (𝒰.f j).appTop.hom).map (Scheme.ΓSpecIso (𝒰.X j)).hom.hom
  have hlj : ∀ j, IsUnit ((l : ℕ) : 𝒰.X j) := fun j => by
    have := hl.map (W.hom.appTop ≫ (𝒰.f j).appTop ≫ (Scheme.ΓSpecIso (𝒰.X j)).hom).hom
    rwa [map_natCast] at this
  let S : ∀ j, Type := fun j => AdjoinRoot (Polynomial.X ^ l - C (b j) : (𝒰.X j)[X])
  have hEt : ∀ j, Algebra.Etale (𝒰.X j) (S j) := fun j =>
    (AdjoinRoot.etale_and_finite_X_pow_sub_C_of_isUnit l (b j) (hlj j) (hb j)).1
  let ψ : ∀ j, Spec (CommRingCat.of (S j)) ⟶ W.left := fun j =>
    Spec.map (CommRingCat.ofHom (algebraMap (𝒰.X j) (S j))) ≫ 𝒰.f j
  have hψ : ∀ j, Etale (ψ j ≫ W.hom) := fun j => by
    have : Etale (Spec.map (CommRingCat.ofHom (algebraMap (𝒰.X j) (S j)))) :=
      (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr (hEt j))
    have : IsOpenImmersion (𝒰.f j) := 𝒰.map_prop j
    have : Etale W.hom := W.prop
    dsimp only [ψ]
    infer_instance
  let Z : 𝒰.I₀ → X.Etale := fun j => @Scheme.Etale.mk X _ (ψ j ≫ W.hom) (hψ j)
  let fZ : ∀ j, Z j ⟶ W := fun j => MorphismProperty.Over.homMk (ψ j) rfl trivial
  have hcov : Sieve.ofArrows Z fZ ∈ X.smallEtaleTopology W := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨y, hy⟩ := 𝒰.covers x
    obtain ⟨z, hz⟩ := AdjoinRoot.comap_surjective_X_pow_sub_C (b (𝒰.idx x)) hl0 y
    refine Set.mem_iUnion.2 ⟨𝒰.idx x, (show (Z (𝒰.idx x)).left from z), ?_⟩
    refine Eq.trans ?_ ((congrArg (𝒰.f (𝒰.idx x)) hz).trans hy)
    rfl
  refine X.smallEtaleTopology.superset_covering ?_ hcov
  rw [Sieve.ofArrows, Sieve.generate_le_iff]
  rintro _ _ ⟨j⟩
  have hr := AdjoinRoot.isUnit_root_X_pow_sub_C (hb j) hl0
  let t : (Γ((Z j).left, ⊤))ˣ :=
    Units.map (Scheme.ΓSpecIso (CommRingCat.of (S j))).inv.hom.toMonoidHom hr.unit
  refine ⟨ULift.up (Additive.ofMul t), ?_⟩
  rw [powerMap_app_apply]
  change _ = (multiplicativePresheaf X).map (fZ j).op (ULift.up (Additive.ofMul a))
  rw [multiplicativePresheaf_map_apply]
  refine congrArg (fun u => ULift.up (Additive.ofMul u)) (Units.ext ?_)
  have e1 : (fZ j).left.appTop a.val =
      (Scheme.ΓSpecIso (CommRingCat.of (S j))).inv (algebraMap (𝒰.X j) (S j) (b j)) := by
    change (Spec.map (CommRingCat.ofHom (algebraMap (𝒰.X j) (S j))) ≫ 𝒰.f j).appTop a.val = _
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Spec_map_appTop_apply]
    rfl
  change ((Scheme.ΓSpecIso (CommRingCat.of (S j))).inv (AdjoinRoot.root _)) ^ l =
    (fZ j).left.appTop a.val
  rw [e1, ← map_pow, AdjoinRoot.root_pow_eq_of_X_pow_sub_C, AdjoinRoot.algebraMap_eq]

/-- **The `l`-th power map of `𝔾_m` is an epimorphism** of sheaves on the small étale site of `X`
when `l` is invertible on `X`. -/
theorem epi_powerMap {l : ℕ} (hl : IsUnit (l : Γ(X, ⊤))) : Epi (powerMap X G l) :=
  (Sheaf.isLocallySurjective_iff_epi' (ModuleCat.{1} Scalar) _).mp
    (isLocallySurjective_powerMap X G hl)

/-- **Exactness of the Kummer sequence.** For a scheme `X` and an integer `l` invertible on `X`,
the Kummer sequence `0 → μ_l → 𝔾_m → 𝔾_m → 0` of sheaves on the small étale site of `X`, whose
last map is the `l`-th power map of the sheaf of units `𝔾_m`, is short exact in the category of
sheaves of abelian groups with Mathlib's abelian structure.

Source: [The Stacks project authors, *The Stacks Project* (Tag 03PL)][stacks-project] and its
proof. -/
theorem kummerExactness_of_isUnit {l : ℕ} (hl : IsUnit (l : Γ(X, ⊤))) : KummerExactness X G l := by
  have : Epi (kummerSequence X G l).g := epi_powerMap X G hl
  have : Mono (kummerSequence X G l).f := by
    change Mono (kernel.ι (powerMap X G l))
    infer_instance
  exact ⟨ShortComplex.ShortExact.mk
    (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel (powerMap X G l)))⟩

end MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients
