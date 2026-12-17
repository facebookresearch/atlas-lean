/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeFinitePageIsomorphism
public import Mathlib.CategoryTheory.CommSq

/-! # Inverse native morphisms from full page isomorphisms

A morphism whose full page maps are isomorphisms has the actual inverse page
maps as a native spectral-sequence inverse. The native homology inverse formula
and the horizontal inverse of the original commutative square prove its
successor compatibility. A single finite page isomorphism supplies this
criterion on the actual restricted tail, rather than on earlier pages.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory HomologicalComplex

universe u v w

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  {E F : SpectralSequence C c r₀}

/-- The actual inverse native morphism uses the inverses of the given full page maps. -/
def nativeInverseOfPageIsos (φ : E ⟶ F)
    (hφ : ∀ (r : ℤ) (hr : r₀ ≤ r), IsIso (φ.hom r hr)) : F ⟶ E where
  hom r hr := by
    letI := hφ r hr
    exact inv (φ.hom r hr)
  comm r r' pq hrr' hr := by
    letI := hφ r hr
    letI := hφ r' (by omega)
    letI : IsIso (homologyMap (φ.hom r hr) pq) := by
      change IsIso ((homologyFunctor C (c r) pq).map (φ.hom r hr))
      infer_instance
    change homologyMap (inv (φ.hom r hr)) pq ≫ (E.iso r r' pq hrr' hr).hom =
      (F.iso r r' pq hrr' hr).hom ≫ (inv (φ.hom r' (by omega))).f pq
    rw [← HomologicalComplex.homologyMap_inv, HomologicalComplex.Hom.inv_f_apply]
    have sq : CommSq (asIso (homologyMap (φ.hom r hr) pq)).hom
        (E.iso r r' pq hrr' hr).hom (F.iso r r' pq hrr' hr).hom
          (asIso ((φ.hom r' (by omega)).f pq)).hom :=
      ⟨φ.comm r r' pq hrr' hr⟩
    exact sq.horiz_inv.w

/-- The original native morphism followed by its actual pagewise inverse is the identity. -/
theorem nativeInverseOfPageIsos_hom_inv_id (φ : E ⟶ F)
    (hφ : ∀ (r : ℤ) (hr : r₀ ≤ r), IsIso (φ.hom r hr)) :
    φ ≫ nativeInverseOfPageIsos φ hφ = 𝟙 E := by
  apply hom_ext
  intro r hr
  letI := hφ r hr
  change φ.hom r hr ≫ inv (φ.hom r hr) = 𝟙 _
  exact IsIso.hom_inv_id _

/-- The actual inverse also recovers the original target native spectral sequence. -/
theorem nativeInverseOfPageIsos_inv_hom_id (φ : E ⟶ F)
    (hφ : ∀ (r : ℤ) (hr : r₀ ≤ r), IsIso (φ.hom r hr)) :
    nativeInverseOfPageIsos φ hφ ≫ φ = 𝟙 F := by
  apply hom_ext
  intro r hr
  letI := hφ r hr
  change inv (φ.hom r hr) ≫ φ.hom r hr = 𝟙 _
  exact IsIso.inv_hom_id _

/-- The full page isomorphisms give an earned isomorphism
in the native spectral-sequence category. -/
def nativeIsoOfPageIsos (φ : E ⟶ F)
    (hφ : ∀ (r : ℤ) (hr : r₀ ≤ r), IsIso (φ.hom r hr)) : E ≅ F where
  hom := φ
  inv := nativeInverseOfPageIsos φ hφ
  hom_inv_id := nativeInverseOfPageIsos_hom_inv_id φ hφ
  inv_hom_id := nativeInverseOfPageIsos_inv_hom_id φ hφ

/-- The earned native isomorphism retains the original morphism exactly. -/
@[simp]
theorem nativeIsoOfPageIsos_hom (φ : E ⟶ F)
    (hφ : ∀ (r : ℤ) (hr : r₀ ≤ r), IsIso (φ.hom r hr)) :
    (nativeIsoOfPageIsos φ hφ).hom = φ := rfl

/-- Full page isomorphisms jointly detect isomorphisms in the native category. -/
theorem nativeHom_isIso_of_pageIsos (φ : E ⟶ F)
    (hφ : ∀ (r : ℤ) (hr : r₀ ≤ r), IsIso (φ.hom r hr)) : IsIso φ := by
  change IsIso (nativeIsoOfPageIsos φ hφ).hom
  infer_instance

/-- The original page functors jointly reflect native spectral-sequence isomorphisms. -/
theorem nativeHom_isIso_iff_pageIsos (φ : E ⟶ F) :
    IsIso φ ↔ ∀ (r : ℤ) (hr : r₀ ≤ r), IsIso (φ.hom r hr) := by
  constructor
  · intro hφ r hr
    letI := hφ
    change IsIso ((pageFunctor C c r₀ r hr).map φ)
    infer_instance
  · exact nativeHom_isIso_of_pageIsos φ

/-- A genuine full finite-page isomorphism gives an isomorphism of the actual native tail. -/
theorem nativeRestrictStartMap_isIso_of_finitePageIso (φ : E ⟶ F) (N : ℕ)
    (hN : IsIso (φ.hom (r₀ + (N : ℤ)) (by omega))) :
    IsIso (restrictStartMap (r₁ := r₀ + (N : ℤ)) φ (by omega)) :=
  nativeHom_isIso_of_pageIsos _
    (nativeRestrictStartMap_pageIsos_of_finitePageIso φ N hN)

/-- A full finite-page quasi-isomorphism gives an actual native tail isomorphism
starting on the next page. -/
theorem nativeRestrictStartMap_isIso_of_finitePageQuasiIso (φ : E ⟶ F) (N : ℕ)
    (hN : QuasiIso (φ.hom (r₀ + (N : ℤ)) (by omega))) :
    IsIso (restrictStartMap (r₁ := r₀ + ((N + 1 : ℕ) : ℤ)) φ (by omega)) :=
  nativeRestrictStartMap_isIso_of_finitePageIso φ (N + 1)
    (nativePageMap_isIso_after_finitePageQuasiIso φ N hN)

end CategoryTheory.SpectralSequence

