/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.Algebra.Homology.QuasiIso
public import MathlibExt.Algebra.Homology.SpectralSequence.RestrictStart

/-! # Propagation of full finite-page isomorphisms of native spectral sequences

A native morphism on the next page is the original homology map conjugated by
the two native successor isomorphisms. A full page isomorphism therefore
propagates through every later page. A full page quasi-isomorphism gives the
same conclusion from the next page. The criterion uses the whole page complex,
because its homology also depends on the neighboring differential objects.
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

/-- The actual successor component is conjugate to the original homology map. -/
@[reassoc]
theorem nativePageMap_successor_factorisation (φ : E ⟶ F)
    (r r' : ℤ) (pq : κ) (hrr' : r + 1 = r') (hr : r₀ ≤ r) :
    (φ.hom r' (by omega)).f pq =
      (E.iso r r' pq hrr' hr).inv ≫ homologyMap (φ.hom r hr) pq ≫
        (F.iso r r' pq hrr' hr).hom := by
  calc
    _ = (E.iso r r' pq hrr' hr).inv ≫
        (E.iso r r' pq hrr' hr).hom ≫ (φ.hom r' (by omega)).f pq := by
      simp only [Iso.inv_hom_id_assoc]
    _ = _ := by rw [← φ.comm r r' pq hrr' hr]

/-- An isomorphism of the full native page complex gives an isomorphism on its successor page. -/
theorem nativePageMap_isIso_successor (φ : E ⟶ F) (r r' : ℤ)
    (hrr' : r + 1 = r') (hr : r₀ ≤ r) [IsIso (φ.hom r hr)] :
    IsIso (φ.hom r' (by omega)) := by
  letI : ∀ pq : κ, IsIso ((φ.hom r' (by omega)).f pq) := fun pq => by
    letI : IsIso (homologyMap (φ.hom r hr) pq) := by
      change IsIso ((homologyFunctor C (c r) pq).map (φ.hom r hr))
      infer_instance
    rw [nativePageMap_successor_factorisation φ r r' pq hrr' hr]
    infer_instance
  exact HomologicalComplex.isIso_of_components _

/-- A quasi-isomorphism of the full native page gives a full isomorphism on its successor page. -/
theorem nativePageMap_isIso_successor_of_quasiIso (φ : E ⟶ F) (r r' : ℤ)
    (hrr' : r + 1 = r') (hr : r₀ ≤ r) [QuasiIso (φ.hom r hr)] :
    IsIso (φ.hom r' (by omega)) := by
  letI : ∀ pq : κ, IsIso ((φ.hom r' (by omega)).f pq) := fun pq => by
    letI : IsIso (homologyMap (φ.hom r hr) pq) :=
      (quasiIsoAt_iff_isIso_homologyMap (φ.hom r hr) pq).1 inferInstance
    rw [nativePageMap_successor_factorisation φ r r' pq hrr' hr]
    infer_instance
  exact HomologicalComplex.isIso_of_components _

/-- A genuine finite-page isomorphism propagates through every finite later offset. -/
theorem nativePageMap_isIso_at_add (φ : E ⟶ F) (N : ℕ)
    (hN : IsIso (φ.hom (r₀ + (N : ℤ)) (by omega))) (k : ℕ) :
    IsIso (φ.hom (r₀ + ((N + k : ℕ) : ℤ)) (by omega)) := by
  induction k with
  | zero =>
      simpa only [Nat.add_zero] using hN
  | succ k ih =>
      letI := ih
      exact nativePageMap_isIso_successor φ
        (r₀ + ((N + k : ℕ) : ℤ)) (r₀ + ((N + (k + 1) : ℕ) : ℤ))
        (by omega) (by omega)

/-- Every integer page beyond the genuine finite isomorphism page has an isomorphic page map. -/
theorem nativePageMap_isIso_of_ge (φ : E ⟶ F) (N : ℕ)
    (hN : IsIso (φ.hom (r₀ + (N : ℤ)) (by omega))) (r : ℤ)
    (hr : r₀ + (N : ℤ) ≤ r) : IsIso (φ.hom r (by omega)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = r₀ + ((N + k : ℕ) : ℤ) := by
    refine ⟨(r - (r₀ + (N : ℤ))).toNat, ?_⟩
    omega
  exact nativePageMap_isIso_at_add φ N hN k

/-- A genuine finite-page isomorphism gives isomorphisms on every page
of the actual native starting-page restriction. -/
theorem nativeRestrictStartMap_pageIsos_of_finitePageIso (φ : E ⟶ F) (N : ℕ)
    (hN : IsIso (φ.hom (r₀ + (N : ℤ)) (by omega))) :
    ∀ (r : ℤ) (hr : r₀ + (N : ℤ) ≤ r),
      IsIso ((restrictStartMap (r₁ := r₀ + (N : ℤ)) φ (by omega)).hom r hr) := by
  intro r hr
  change IsIso (φ.hom r (by omega))
  exact nativePageMap_isIso_of_ge φ N hN r hr

/-- The actual next page after a genuine finite-page quasi-isomorphism is isomorphic. -/
theorem nativePageMap_isIso_after_finitePageQuasiIso (φ : E ⟶ F) (N : ℕ)
    (hN : QuasiIso (φ.hom (r₀ + (N : ℤ)) (by omega))) :
    IsIso (φ.hom (r₀ + ((N + 1 : ℕ) : ℤ)) (by omega)) := by
  letI := hN
  exact nativePageMap_isIso_successor_of_quasiIso φ
    (r₀ + (N : ℤ)) (r₀ + ((N + 1 : ℕ) : ℤ)) (by omega) (by omega)

end CategoryTheory.SpectralSequence

