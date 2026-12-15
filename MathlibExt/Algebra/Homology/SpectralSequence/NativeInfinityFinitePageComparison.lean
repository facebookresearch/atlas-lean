/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativePagewiseIsomorphism
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityRestartComposition

/-! # Genuine infinity comparison from a full finite-page isomorphism

A full finite-page isomorphism gives an actual isomorphism of the native
restricted tail. Mapping that isomorphism by the native infinity functor and
using the original finite restart comparisons gives the original infinity
morphism. The comparison is independent of its finite witnessing page and
retains composition and arbitrary commutative native morphism squares.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v w

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  {E F G E' F' : SpectralSequence C c r₀}

/-- Every original native infinity morphism factors through its actual finite restart. -/
theorem nativeInfinityMap_restart_factorisation (φ : E ⟶ F) (pq : κ) (N : ℕ) :
    nativeInfinityMap φ pq =
      (nativeInfinityRestrictStartIso E pq N).hom ≫
        nativeInfinityMap
          (restrictStartMap (r₁ := r₀ + (N : ℤ)) φ (by omega)) pq ≫
            (nativeInfinityRestrictStartIso F pq N).inv := by
  symm
  rw [nativeInfinityRestrictStartIso_inv_naturality, Iso.hom_inv_id_assoc]

/-- A full finite-page isomorphism gives an actual infinity isomorphism through
the earned native tail isomorphism and the original restart comparisons. -/
def nativeInfinityFinitePageComparisonIso (φ : E ⟶ F) (pq : κ) (N : ℕ)
    (hN : IsIso (φ.hom (r₀ + (N : ℤ)) (by omega))) :
    nativeInfinityPage E pq ≅ nativeInfinityPage F pq := by
  let ψ := restrictStartMap (r₁ := r₀ + (N : ℤ)) φ (by omega)
  letI : IsIso ψ := nativeRestrictStartMap_isIso_of_finitePageIso φ N hN
  exact nativeInfinityRestrictStartIso E pq N ≪≫
    (nativeInfinityPageFunctor (C := C) (c := c) (r₀ := r₀ + (N : ℤ)) pq).mapIso
      (asIso ψ) ≪≫ (nativeInfinityRestrictStartIso F pq N).symm

/-- The earned infinity comparison retains exactly the original native infinity morphism. -/
@[simp]
theorem nativeInfinityFinitePageComparisonIso_hom (φ : E ⟶ F) (pq : κ) (N : ℕ)
    (hN : IsIso (φ.hom (r₀ + (N : ℤ)) (by omega))) :
    (nativeInfinityFinitePageComparisonIso φ pq N hN).hom = nativeInfinityMap φ pq := by
  change (nativeInfinityRestrictStartIso E pq N).hom ≫
      nativeInfinityMap
        (restrictStartMap (r₁ := r₀ + (N : ℤ)) φ (by omega)) pq ≫
          (nativeInfinityRestrictStartIso F pq N).inv = nativeInfinityMap φ pq
  exact (nativeInfinityMap_restart_factorisation φ pq N).symm

/-- A full genuine finite-page isomorphism makes the original infinity morphism isomorphic. -/
theorem nativeInfinityMap_isIso_of_finitePageIso (φ : E ⟶ F) (pq : κ) (N : ℕ)
    (hN : IsIso (φ.hom (r₀ + (N : ℤ)) (by omega))) :
    IsIso (nativeInfinityMap φ pq) := by
  rw [← nativeInfinityFinitePageComparisonIso_hom φ pq N hN]
  infer_instance

/-- A full genuine finite-page quasi-isomorphism gives an original infinity isomorphism
by the earned next-page isomorphism. -/
theorem nativeInfinityMap_isIso_of_finitePageQuasiIso (φ : E ⟶ F) (pq : κ) (N : ℕ)
    (hN : QuasiIso (φ.hom (r₀ + (N : ℤ)) (by omega))) :
    IsIso (nativeInfinityMap φ pq) :=
  nativeInfinityMap_isIso_of_finitePageIso φ pq (N + 1)
    (nativePageMap_isIso_after_finitePageQuasiIso φ N hN)

/-- The actual infinity comparison is independent of which full finite-page
isomorphism supplies it. -/
theorem nativeInfinityFinitePageComparisonIso_independent
    (φ : E ⟶ F) (pq : κ) (N M : ℕ)
    (hN : IsIso (φ.hom (r₀ + (N : ℤ)) (by omega)))
    (hM : IsIso (φ.hom (r₀ + (M : ℤ)) (by omega))) :
    nativeInfinityFinitePageComparisonIso φ pq N hN =
      nativeInfinityFinitePageComparisonIso φ pq M hM := by
  apply Iso.ext
  rw [nativeInfinityFinitePageComparisonIso_hom, nativeInfinityFinitePageComparisonIso_hom]

/-- The comparison of the actual identity morphism is the original infinity identity. -/
theorem nativeInfinityFinitePageComparisonIso_id
    (E : SpectralSequence C c r₀) (pq : κ) (N : ℕ) :
    nativeInfinityFinitePageComparisonIso (𝟙 E) pq N
      (by change IsIso (𝟙 (E.page (r₀ + (N : ℤ)) (by omega))); infer_instance) =
        Iso.refl (nativeInfinityPage E pq) := by
  apply Iso.ext
  simp only [nativeInfinityFinitePageComparisonIso_hom, nativeInfinityMap_id, Iso.refl_hom]

/-- Actual finite-page comparisons retain composition of original native morphisms. -/
theorem nativeInfinityFinitePageComparisonIso_comp
    (φ : E ⟶ F) (ψ : F ⟶ G) (pq : κ) (N : ℕ)
    (hφ : IsIso (φ.hom (r₀ + (N : ℤ)) (by omega)))
    (hψ : IsIso (ψ.hom (r₀ + (N : ℤ)) (by omega))) :
    nativeInfinityFinitePageComparisonIso (φ ≫ ψ) pq N
      (by
        letI := hφ
        letI := hψ
        change IsIso (φ.hom (r₀ + (N : ℤ)) (by omega) ≫
          ψ.hom (r₀ + (N : ℤ)) (by omega))
        infer_instance) =
      nativeInfinityFinitePageComparisonIso φ pq N hφ ≪≫
        nativeInfinityFinitePageComparisonIso ψ pq N hψ := by
  apply Iso.ext
  simp only [Iso.trans_hom, nativeInfinityFinitePageComparisonIso_hom, nativeInfinityMap_comp]

/-- A commutative square of actual native morphisms gives the corresponding comparison square.
The two vertical morphisms need not be isomorphisms. -/
@[reassoc]
theorem nativeInfinityFinitePageComparisonIso_naturality
    (φ : E ⟶ F) (φ' : E' ⟶ F') (α : E ⟶ E') (β : F ⟶ F')
    (w : φ ≫ β = α ≫ φ') (pq : κ) (N M : ℕ)
    (hφ : IsIso (φ.hom (r₀ + (N : ℤ)) (by omega)))
    (hφ' : IsIso (φ'.hom (r₀ + (M : ℤ)) (by omega))) :
    (nativeInfinityFinitePageComparisonIso φ pq N hφ).hom ≫ nativeInfinityMap β pq =
      nativeInfinityMap α pq ≫ (nativeInfinityFinitePageComparisonIso φ' pq M hφ').hom := by
  rw [nativeInfinityFinitePageComparisonIso_hom, nativeInfinityFinitePageComparisonIso_hom,
    ← nativeInfinityMap_comp, w, nativeInfinityMap_comp]

end CategoryTheory.SpectralSequence

