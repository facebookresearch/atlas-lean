/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityRestartProjection
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-! # Finite-page zero criteria for the genuine native infinity page

The original infinity cycles are a subobject of the original initial-page
object, and their original quotient projection is epic. A zero finite-page
object gives this criterion after the actual finite restart. A zero finite
homology object gives a zero successor-page object through the original native
successor isomorphism. No exchange of images with a limit is required.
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

/-- A zero original initial-page object has zero genuine native infinity quotient. -/
theorem nativeInfinityPage_isZero_of_initial_isZero
    (E : SpectralSequence C c r₀) (pq : κ)
    (h : IsZero ((E.page (r₀ + (0 : ℕ)) (by omega)).X pq)) :
    IsZero (nativeInfinityPage E pq) :=
  IsZero.of_epi (nativeInfinityPageProjection E pq)
    (IsZero.of_mono (nativeInfinityCycles E pq).arrow h)

/-- A zero object on a genuine finite page makes the original native infinity quotient zero. -/
theorem nativeInfinityPage_isZero_of_finitePageX
    (E : SpectralSequence C c r₀) (pq : κ) (N : ℕ)
    (h : IsZero ((E.page (r₀ + (N : ℤ)) (by omega)).X pq)) :
    IsZero (nativeInfinityPage E pq) := by
  have h' : IsZero ((E.page (r₀ + ((N + 0 : ℕ) : ℤ)) (by omega)).X pq) := by
    simpa only [Nat.add_zero] using h
  exact (nativeInfinityPage_isZero_of_initial_isZero
    (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq
      (h'.of_iso (nativeRestartPageXIso E pq N 0))).of_iso
        (nativeInfinityRestrictStartIso E pq N)

/-- If the whole genuine finite page complex is zero, each original infinity quotient is zero. -/
theorem nativeInfinityPage_isZero_of_finitePage
    (E : SpectralSequence C c r₀) (N : ℕ)
    (h : IsZero (E.page (r₀ + (N : ℤ)) (by omega))) (pq : κ) :
    IsZero (nativeInfinityPage E pq) := by
  apply nativeInfinityPage_isZero_of_finitePageX E pq N
  apply (IsZero.iff_id_eq_zero _).2
  have hx := congrArg
    (fun f : E.page (r₀ + (N : ℤ)) (by omega) ⟶
      E.page (r₀ + (N : ℤ)) (by omega) => f.f pq)
      ((IsZero.iff_id_eq_zero _).1 h)
  simpa only [HomologicalComplex.id_f, HomologicalComplex.zero_f] using hx

/-- A zero homology object on a genuine finite page gives a zero original infinity quotient
through the actual successor-page isomorphism. -/
theorem nativeInfinityPage_isZero_of_finiteHomology
    (E : SpectralSequence C c r₀) (pq : κ) (N : ℕ)
    (h : IsZero ((E.page (r₀ + (N : ℤ)) (by omega)).homology pq)) :
    IsZero (nativeInfinityPage E pq) := by
  have hn : IsZero ((E.page (r₀ + ((N + 1 : ℕ) : ℤ)) (by omega)).X pq) :=
    h.of_iso (E.iso (r₀ + (N : ℤ)) (r₀ + ((N + 1 : ℕ) : ℤ))
      pq (by omega) (by omega)).symm
  exact nativeInfinityPage_isZero_of_finitePageX E pq (N + 1) hn

end CategoryTheory.SpectralSequence

