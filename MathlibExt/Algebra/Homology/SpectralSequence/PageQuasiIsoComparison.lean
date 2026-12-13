/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import MathlibExt.Algebra.Homology.SpectralSequence.MapFunctorHom

/-!
# Comparison from one page of a spectral sequence

A morphism of full spectral sequences is a quasi-isomorphism on page `r`
if and only if its map on page `r + 1` is an isomorphism. Such a comparison
is therefore invertible on every subsequent page, with no convergence or
boundedness assumption.

The criterion holds in any abelian coefficient category and for arbitrary
integer-indexed complex shapes. It applies objectwise to diagrams and is
preserved by additive coefficient functors preserving homology.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD uK uJ vJ

namespace CategoryTheory.SpectralSequence

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {K : Type uK} {c : ℤ → ComplexShape K} {r₀ : ℤ}
  {X Y : SpectralSequence C c r₀}

/-- The original successor isomorphisms express the map on page homology
through the actual map on the next page. -/
theorem homologyMap_hom_eq_successor (φ : X ⟶ Y) (r : ℤ) (hr : r₀ ≤ r) (p : K) :
    homologyMap (φ.hom r hr) p =
      ((X.iso r (r + 1) p rfl hr).hom ≫ (φ.hom (r + 1) (by lia)).f p) ≫
        (Y.iso r (r + 1) p rfl hr).inv := by
  calc
    _ = (homologyMap (φ.hom r hr) p ≫ (Y.iso r (r + 1) p rfl hr).hom) ≫
        (Y.iso r (r + 1) p rfl hr).inv := by
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = _ := by rw [φ.comm r (r + 1) p rfl hr]

/-- Each next-page component is the map on the original page homology
conjugated by the two successor isomorphisms. -/
theorem hom_successor_f_eq (φ : X ⟶ Y) (r : ℤ) (hr : r₀ ≤ r) (p : K) :
    (φ.hom (r + 1) (by lia)).f p =
      (X.iso r (r + 1) p rfl hr).inv ≫
        homologyMap (φ.hom r hr) p ≫ (Y.iso r (r + 1) p rfl hr).hom := by
  calc
    _ = (X.iso r (r + 1) p rfl hr).inv ≫
        ((X.iso r (r + 1) p rfl hr).hom ≫ (φ.hom (r + 1) (by lia)).f p) := by
      rw [Iso.inv_hom_id_assoc]
    _ = _ := by rw [← φ.comm r (r + 1) p rfl hr]

/-- A comparison on page `r` is a quasi-isomorphism in degree `p` exactly
when the corresponding component on page `r + 1` is invertible. -/
theorem quasiIsoAt_hom_iff_isIso_successor_f
    (φ : X ⟶ Y) (r : ℤ) (hr : r₀ ≤ r) (p : K) :
    QuasiIsoAt (φ.hom r hr) p ↔ IsIso ((φ.hom (r + 1) (by lia)).f p) := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  constructor
  · intro h
    letI := h
    rw [hom_successor_f_eq φ r hr p]
    infer_instance
  · intro h
    letI := h
    rw [homologyMap_hom_eq_successor φ r hr p]
    infer_instance

/-- A full comparison is a quasi-isomorphism on one page exactly when its
actual next-page complex morphism is an isomorphism. -/
theorem quasiIso_hom_iff_isIso_successor
    (φ : X ⟶ Y) (r : ℤ) (hr : r₀ ≤ r) :
    QuasiIso (φ.hom r hr) ↔ IsIso (φ.hom (r + 1) (by lia)) := by
  constructor
  · intro h
    letI := h
    letI : ∀ p, IsIso ((φ.hom (r + 1) (by lia)).f p) :=
      fun p => (quasiIsoAt_hom_iff_isIso_successor_f φ r hr p).mp inferInstance
    exact HomologicalComplex.isIso_of_components (φ.hom (r + 1) (by lia))
  · intro h
    letI := h
    rw [quasiIso_iff]
    intro p
    apply (quasiIsoAt_hom_iff_isIso_successor_f φ r hr p).mpr
    exact inferInstanceAs (IsIso ((HomologicalComplex.eval C (c (r + 1)) p).map
      (φ.hom (r + 1) (by lia))))

/-- An invertible page comparison remains invertible through any natural
number of successors, using the original full morphism throughout. -/
theorem isIso_hom_add_nat (φ : X ⟶ Y) (r : ℤ) (hr : r₀ ≤ r)
    [IsIso (φ.hom r hr)] (n : ℕ) : IsIso (φ.hom (r + (n : ℤ)) (by lia)) := by
  let P : ℤ → Prop := fun s => ∀ hs : r₀ ≤ s, IsIso (φ.hom s hs)
  have hall : ∀ n : ℕ, P (r + (n : ℤ)) := by
    intro n
    induction n with
    | zero =>
      have hbase : P r := by intro hs; infer_instance
      exact (congrArg P (by lia : r = r + ((0 : ℕ) : ℤ))).mp hbase
    | succ n ih =>
      have hnext : P (r + (n : ℤ) + 1) := by
        intro hs
        letI : IsIso (φ.hom (r + (n : ℤ)) (by lia)) := ih (by lia)
        exact (quasiIso_hom_iff_isIso_successor φ (r + (n : ℤ)) (by lia)).mp inferInstance
      exact (congrArg P (by lia : r + (n : ℤ) + 1 = r + ((n + 1 : ℕ) : ℤ))).mp hnext
  exact hall n (by lia)

/-- A quasi-isomorphism on page `r` gives actual isomorphisms on pages
`r + 1 + n` for every `n : ℕ`; invertibility on page `r` is not required. -/
theorem isIso_hom_successor_add_nat_of_quasiIso
    (φ : X ⟶ Y) (r : ℤ) (hr : r₀ ≤ r) [QuasiIso (φ.hom r hr)] (n : ℕ) :
    IsIso (φ.hom (r + 1 + (n : ℤ)) (by lia)) := by
  letI : IsIso (φ.hom (r + 1) (by lia)) :=
    (quasiIso_hom_iff_isIso_successor φ r hr).mp inferInstance
  exact isIso_hom_add_nat φ (r + 1) (by lia) n

variable {J : Type uJ} [Category.{vJ} J]
  {F G : J ⥤ SpectralSequence C c r₀}

/-- A diagram comparison that is a quasi-isomorphism on page `r` at every
object becomes a natural isomorphism after evaluation at any later page. -/
theorem isIso_whiskerRight_laterPage_of_quasiIso
    (α : F ⟶ G) (r : ℤ) (hr : r₀ ≤ r)
    [∀ j, QuasiIso ((α.app j).hom r hr)] (n : ℕ) :
    IsIso (Functor.whiskerRight α
      (pageFunctor C c r₀ (r + 1 + (n : ℤ)) (by lia))) := by
  letI : ∀ j, IsIso ((Functor.whiskerRight α
      (pageFunctor C c r₀ (r + 1 + (n : ℤ)) (by lia))).app j) :=
    fun j => isIso_hom_successor_add_nat_of_quasiIso (α.app j) r hr n
  exact NatIso.isIso_of_isIso_app _

end CategoryTheory.SpectralSequence

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {K : Type uK} {c : ℤ → ComplexShape K} {r₀ : ℤ}
  (T : C ⥤ D) [T.Additive] [T.PreservesHomology]

/-- Additive homology-preserving coefficient transport preserves the
one-page quasi-isomorphism comparison and all its later page isomorphisms. -/
theorem isIso_mapSpectralSequenceHom_laterPage_of_quasiIso
    {X Y : SpectralSequence C c r₀} (φ : X ⟶ Y) (r : ℤ) (hr : r₀ ≤ r)
    [QuasiIso (φ.hom r hr)] (n : ℕ) :
    IsIso ((T.mapSpectralSequenceHom φ).hom (r + 1 + (n : ℤ)) (by lia)) := by
  letI : QuasiIso ((T.mapSpectralSequenceHom φ).hom r hr) := by
    change QuasiIso ((T.mapHomologicalComplex (c r)).map (φ.hom r hr))
    infer_instance
  exact SpectralSequence.isIso_hom_successor_add_nat_of_quasiIso
    (T.mapSpectralSequenceHom φ) r hr n

/-- Exact coefficient transport of a diagram comparison preserves its
later-page natural isomorphisms, with the same index category and page bound. -/
theorem isIso_whiskerRight_mapped_laterPage_of_quasiIso
    {J : Type uJ} [Category.{vJ} J]
    {F G : J ⥤ SpectralSequence C c r₀} (α : F ⟶ G)
    (r : ℤ) (hr : r₀ ≤ r) [∀ j, QuasiIso ((α.app j).hom r hr)] (n : ℕ) :
    IsIso (Functor.whiskerRight (Functor.whiskerRight α T.mapSpectralSequenceFunctor)
      (SpectralSequence.pageFunctor D c r₀ (r + 1 + (n : ℤ)) (by lia))) := by
  letI : ∀ j, IsIso ((Functor.whiskerRight
      (Functor.whiskerRight α T.mapSpectralSequenceFunctor)
      (SpectralSequence.pageFunctor D c r₀ (r + 1 + (n : ℤ)) (by lia))).app j) :=
    fun j => isIso_mapSpectralSequenceHom_laterPage_of_quasiIso T (α.app j) r hr n
  exact NatIso.isIso_of_isIso_app _

end CategoryTheory.Functor
