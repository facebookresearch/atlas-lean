/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import MathlibExt.Analysis.InnerProductSpace.TraceClass

/-! # The trace-class ideal on a complex Hilbert space -/

open scoped ENNReal InnerProductSpace

namespace ContinuousLinearMap

universe u v

/-- **The trace-class ideal and its cyclic trace.** Let $H$ be a complex Hilbert space, not
necessarily separable. For a bounded operator $A$ and an orthonormal basis $(e_i)$ of $H$,
the nonnegative sum $\sum_i \langle |A|e_i,e_i\rangle$ is finite if and only if $A$ is trace
class, independently of the basis. Here $|A|$ is the positive square root of $A^*A$.
The trace-class operators form a complex vector space of compact operators closed under adjoints
and under multiplication on either side by any bounded operator. On this ideal there is a
complex-linear trace $\operatorname{tr}$: in every orthonormal basis, the sum
$\sum_i \langle e_i,Ae_i\rangle$ converges absolutely to $\operatorname{tr}(A)$, with the inner
product linear in its second argument. For trace-class $A$ and bounded $B$,
$\operatorname{tr}(AB)=\operatorname{tr}(BA)$.

Source: J. Peterson, [*Notes on von Neumann algebras*](https://math.vanderbilt.edu/peters10/teaching/spring2013/vonNeumannAlgebras.pdf),
Vanderbilt University course notes, version of April 5, 2013, §2.1: Lemma 2.1.1, Corollary
2.1.3, Lemma 2.1.4 and Theorem 2.1.5; the finite-rank approximation remark after Theorem
2.1.5 and Theorem 2.3.1 give compactness. -/
theorem_wanted exists_traceClass_ideal_trace
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    ∃ (J : Submodule ℂ (H →L[ℂ] H)) (tr : J →ₗ[ℂ] ℂ),
      (∀ A : H →L[ℂ] H, A ∈ J ↔ A.IsTraceClass) ∧
      (∀ (A : H →L[ℂ] H) (ι : Type v) (b : HilbertBasis ι ℂ H),
        b.traceMass A < ∞ ↔ A.IsTraceClass) ∧
      ∀ A : J, IsCompactOperator A.val ∧ A.val.adjoint ∈ J ∧
        (∀ (ι : Type v) (b : HilbertBasis ι ℂ H),
          ∃ h : Summable (fun i => ‖⟪b i, A.val (b i)⟫_ℂ‖), b.basisTrace A.val h = tr A) ∧
        ∀ B : H →L[ℂ] H, ∃ (hAB : A.val * B ∈ J) (hBA : B * A.val ∈ J),
          tr ⟨A.val * B, hAB⟩ = tr ⟨B * A.val, hBA⟩

end ContinuousLinearMap
