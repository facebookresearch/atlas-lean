/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityRestartCoherence
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.EqToHom

/-! # Natural-isomorphism coherence of the native infinity restart functors

The native infinity functor and the actual starting-page restriction functors
satisfy the same unit and composition diagrams as their original cycle and
quotient maps. The final functor equality only normalizes the actual successive
restriction functors and the arithmetic sum of the finite offsets.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- Zero restriction leaves the actual native infinity functor unchanged. -/
theorem nativeRestartZeroFunctorEq (pq : κ) :
    nativeInfinityPageFunctor (C := C) (c := c) (r₀ := r₀) pq =
      restrictStartFunctor (C := C) (c := c) (r₀ := r₀)
        (r₁ := r₀ + (0 : ℕ)) (by omega) ⋙
          nativeInfinityPageFunctor (C := C) (c := c) (r₀ := r₀ + (0 : ℕ)) pq := by
  simp only [Nat.cast_zero, add_zero, restrictStartFunctor_self, Functor.id_comp]

/-- Two successive restrictions give the same actual final infinity functor as their sum. -/
theorem nativeRestartAddFunctorEq (pq : κ) (N M : ℕ) :
    restrictStartFunctor (C := C) (c := c) (r₀ := r₀)
        (r₁ := r₀ + (N : ℤ)) (by omega) ⋙
      (restrictStartFunctor (C := C) (c := c) (r₀ := r₀ + (N : ℤ))
          (r₁ := (r₀ + (N : ℤ)) + (M : ℤ)) (by omega) ⋙
        nativeInfinityPageFunctor (C := C) (c := c)
          (r₀ := (r₀ + (N : ℤ)) + (M : ℤ)) pq) =
      restrictStartFunctor (C := C) (c := c) (r₀ := r₀)
          (r₁ := r₀ + ((N + M : ℕ) : ℤ)) (by omega) ⋙
        nativeInfinityPageFunctor (C := C) (c := c)
          (r₀ := r₀ + ((N + M : ℕ) : ℤ)) pq := by
  simp only [Nat.cast_add, add_assoc, ← Functor.assoc, restrictStartFunctor_trans]

/-- The actual zero-offset natural isomorphism is the original functor identity chart. -/
theorem nativeInfinityRestrictStartNatIso_zero (pq : κ) :
    nativeInfinityRestrictStartNatIso (C := C) (c := c) (r₀ := r₀) pq 0 =
      eqToIso (nativeRestartZeroFunctorEq (C := C) (c := c) (r₀ := r₀) pq) := by
  apply Iso.ext
  ext E
  change (nativeInfinityRestrictStartIso E pq 0).hom =
    (eqToHom (nativeRestartZeroFunctorEq (C := C) (c := c) (r₀ := r₀) pq)).app E
  exact (nativeInfinityRestrictStartIso_zero_hom E pq).trans
    (eqToHom_app (nativeRestartZeroFunctorEq (C := C) (c := c) (r₀ := r₀) pq) E).symm

/-- Whiskering the second actual restart comparison gives the direct summed-offset
natural isomorphism after the original final functor equality. -/
theorem nativeInfinityRestrictStartNatIso_trans (pq : κ) (N M : ℕ) :
    nativeInfinityRestrictStartNatIso (C := C) (c := c) (r₀ := r₀) pq N ≪≫
      Functor.isoWhiskerLeft
        (restrictStartFunctor (C := C) (c := c) (r₀ := r₀)
          (r₁ := r₀ + (N : ℤ)) (by omega))
        (nativeInfinityRestrictStartNatIso (C := C) (c := c)
          (r₀ := r₀ + (N : ℤ)) pq M) ≪≫
      eqToIso (nativeRestartAddFunctorEq (C := C) (c := c) (r₀ := r₀) pq N M) =
        nativeInfinityRestrictStartNatIso (C := C) (c := c) (r₀ := r₀) pq (N + M) := by
  apply Iso.ext
  ext E
  change (nativeInfinityRestrictStartIso E pq N).hom ≫
      (nativeInfinityRestrictStartIso
        (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq M).hom ≫
          (eqToHom (nativeRestartAddFunctorEq (C := C) (c := c) (r₀ := r₀) pq N M)).app E =
    (nativeInfinityRestrictStartIso E pq (N + M)).hom
  rw [eqToHom_app]
  exact nativeInfinityRestrictStartIso_trans_hom E pq N M

end CategoryTheory.SpectralSequence

