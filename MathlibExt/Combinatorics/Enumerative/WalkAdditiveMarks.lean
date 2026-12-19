/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.WalkLengthSeries
public import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! # Walk series with additive integer marks

Only the length is a formal power-series variable. Each length coefficient
is a finite Laurent polynomial in the mark variables, including negative
exponents. The identity uses no topology or analytic convergence.

Source: Pemantle, Wilson and Melczer, <https://acsvproject.com/PemantleWilsonMelczer23.pdf>,
§6.1 and §12.4, pp. 151 and 410.
-/

@[expose] public section

open scoped BigOperators
open PowerSeries

namespace MetaMathlibExt.WalkSeries

variable {S R : Type*} {d : ℕ}

/-- Laurent polynomials in `d` mark variables over `R`: finite formal sums
of monomials with exponent vectors in `ℤᵈ`, with convolution multiplication.

Source: Pemantle, Wilson and Melczer,
<https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=151>, §6.1, p. 151. -/
abbrev MarkLaurent (R : Type*) [Semiring R] (d : ℕ) := AddMonoidAlgebra R (Fin d → ℤ)

/-- The marked transfer matrix has `Mᵤᵥ y^(f(u,v))` in entry `(u,v)`.
A zero matrix entry still gives zero, regardless of the assigned mark.

Source: Pemantle, Wilson and Melczer,
<https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=410>, §12.4, p. 410. -/
noncomputable def markedMatrix [Semiring R] (M : Matrix S S R) (f : S → S → Fin d → ℤ) :
    Matrix S S (MarkLaurent R d) :=
  fun u v => AddMonoidAlgebra.single (f u v) (M u v)

/-- The sum of the marks of a length-`n` walk, with empty sum zero.

Source: Pemantle, Wilson and Melczer,
<https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=410>, §12.4, p. 410. -/
def totalMark (f : S → S → Fin d → ℤ) {n : ℕ} (p : Fin (n + 1) → S) : Fin d → ℤ :=
  ∑ t : Fin n, f (p t.castSucc) (p t.succ)

/-- The product of single Laurent monomials has the sum of their exponent
vectors and the product of their coefficients.

Derived here by the finite product rule for the additive monoid algebra.

Source: Pemantle, Wilson and Melczer,
<https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=151>, §6.1, p. 151. -/
theorem prod_markMonomial [CommSemiring R] {T : Type*} (s : Finset T)
    (f : T → Fin d → ℤ) (w : T → R) :
    (∏ t ∈ s, AddMonoidAlgebra.single (f t) (w t) : MarkLaurent R d) =
      AddMonoidAlgebra.single (∑ t ∈ s, f t) (∏ t ∈ s, w t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht, Finset.prod_insert ht, ih,
      AddMonoidAlgebra.single_mul_single]

variable [Fintype S] [DecidableEq S]

/-- The marked walk series, constructed directly as a finite walk sum in each
length. A walk contributes one Laurent monomial at its total signed mark.

Source: Pemantle, Wilson and Melczer,
<https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=410>, §12.4, p. 410. -/
noncomputable def markedSeries [CommSemiring R] (M : Matrix S S R) (f : S → S → Fin d → ℤ) :
    Matrix S S (PowerSeries (MarkLaurent R d)) :=
  fun i j => PowerSeries.mk fun n =>
    ∑ p ∈ walks n i j,
      AddMonoidAlgebra.single (totalMark f p) (∏ t : Fin n, M (p t.castSucc) (p t.succ))

/-- The walk sum with additive marks is the length series in which the
ordinary step weights have been replaced by Laurent monomials.

Derived here by multiplying monomials along each vertex sequence.

Source: Pemantle, Wilson and Melczer,
<https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=410>, §12.4, p. 410. -/
theorem markedSeries_eq_lengthSeries [CommSemiring R]
    (M : Matrix S S R) (f : S → S → Fin d → ℤ) :
    markedSeries M f = lengthSeries (markedMatrix M f) := by
  apply Matrix.ext
  intro i j
  apply PowerSeries.ext
  intro n
  simp only [markedSeries, lengthSeries, coeff_mk]
  apply Finset.sum_congr rfl
  intro p _
  exact (prod_markMonomial Finset.univ (fun t : Fin n => f (p t.castSucc) (p t.succ))
    (fun t => M (p t.castSucc) (p t.succ))).symm

/-- The Laurent-marked walk series is `(I − XB)⁻¹` as a matrix of formal
power series in the length variable, where `B` is the marked transfer matrix.

Source: Pemantle, Wilson and Melczer,
<https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=410>, §12.4, p. 410;
Flajolet and Sedgewick, <https://ac.cs.princeton.edu/home/AC.pdf>, §V.5.1, p. 340. -/
theorem markedSeries_resolvent [CommRing R] (M : Matrix S S R) (f : S → S → Fin d → ℤ) :
    markedSeries M f = (kernel (markedMatrix M f))⁻¹ := by
  rw [markedSeries_eq_lengthSeries]
  exact (lengthSeries_resolvent _).1

/-- The coefficient at length `n` and signed mark `k` in the inverse is the
sum of the ordinary weights of exactly those walks whose total mark is `k`.

Derived here by extracting the Laurent coefficient after the length coefficient.

Source: Pemantle, Wilson and Melczer,
<https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=410>, §12.4, p. 410. -/
theorem coeff_markedResolvent [CommRing R] (M : Matrix S S R) (f : S → S → Fin d → ℤ)
    (n : ℕ) (i j : S) (k : Fin d → ℤ) :
    (coeff n ((kernel (markedMatrix M f))⁻¹ i j)).coeff k =
      ∑ p ∈ (walks n i j).filter (fun p => totalMark f p = k),
        ∏ t : Fin n, M (p t.castSucc) (p t.succ) := by
  classical
  rw [← markedSeries_resolvent, markedSeries, coeff_mk, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  exact Finsupp.single_apply

end MetaMathlibExt.WalkSeries
