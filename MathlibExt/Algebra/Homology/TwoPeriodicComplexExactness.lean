/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.TwoPeriodicComplexData
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Exactness of two-object periodic complexes

Every positive-degree short complex is identified with one of the two
given short complexes. Their exactness therefore proves positive-degree
exactness of the native periodic complex, with the original maps retained
under explicit component charts.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CategoryTheory.TwoPeriodicComplexData

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (D : TwoPeriodicComplexData C)

/-- The short complex occurring in a positive even degree. -/
def evenShortComplex : ShortComplex C := ShortComplex.mk D.d₁₀ D.d₀₁ D.zero₁

/-- The short complex occurring in a positive odd degree. -/
def oddShortComplex : ShortComplex C := ShortComplex.mk D.d₀₁ D.d₁₀ D.zero₀

/-- Two consecutive differentials around degree n+1. -/
def consecutiveShortComplex (n : ℕ) : ShortComplex C :=
  ShortComplex.mk (D.complex.d (n + 2) (n + 1)) (D.complex.d (n + 1) n)
    (D.complex.d_comp_d _ _ _)

/-- The native positive even-degree short complex retains d₁₀ and d₀₁. -/
def consecutiveShortComplexIsoEven (n : ℕ) (h : Even (n + 1)) :
    D.consecutiveShortComplex n ≅ D.evenShortComplex :=
  ShortComplex.isoMk
    (D.termIsoOdd (n + 2) (by simpa only [Nat.even_add_one, not_not] using h))
    (D.termIsoEven (n + 1) h)
    (D.termIsoOdd n (by simpa only [Nat.even_add_one] using h))
    (D.complex_d_even (n + 1) h).symm
    (D.complex_d_odd n (by simpa only [Nat.even_add_one] using h)).symm

/-- The native positive odd-degree short complex retains d₀₁ and d₁₀. -/
def consecutiveShortComplexIsoOdd (n : ℕ) (h : ¬ Even (n + 1)) :
    D.consecutiveShortComplex n ≅ D.oddShortComplex :=
  ShortComplex.isoMk
    (D.termIsoEven (n + 2) (by simpa only [Nat.even_add_one] using h))
    (D.termIsoOdd (n + 1) h)
    (D.termIsoEven n (by simpa only [Nat.even_add_one, not_not] using h))
    (D.complex_d_odd (n + 1) h).symm
    (D.complex_d_even n (by simpa only [Nat.even_add_one, not_not] using h)).symm

/-- The two given exactness laws imply exactness in every positive chain degree. -/
theorem complex_exactAt_succ (h₀ : D.evenShortComplex.Exact)
    (h₁ : D.oddShortComplex.Exact) (n : ℕ) : D.complex.ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
  change (D.consecutiveShortComplex n).Exact
  by_cases h : Even (n + 1)
  · exact (ShortComplex.exact_iff_of_iso (D.consecutiveShortComplexIsoEven n h)).2 h₀
  · exact (ShortComplex.exact_iff_of_iso (D.consecutiveShortComplexIsoOdd n h)).2 h₁

/-- Exactness holds at every degree other than zero. -/
theorem complex_exactAt (h₀ : D.evenShortComplex.Exact)
    (h₁ : D.oddShortComplex.Exact) (n : ℕ) (hn : n ≠ 0) : D.complex.ExactAt n := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ n => exact D.complex_exactAt_succ h₀ h₁ n

end CategoryTheory.TwoPeriodicComplexData
