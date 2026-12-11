/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Ring

/-! # The trace of an operator satisfying a fifth-power identity -/

open Module LinearMap Complex

namespace Module.End

private lemma gaussian_of_pow_five {w : ℂ} (hw : w ^ 5 = w) : w ∈ GaussianInt.toComplex.range := by
  have hi : I ∈ GaussianInt.toComplex.range := by
    refine ⟨⟨0, 1⟩, ?_⟩; change ((⟨0, 1⟩ : GaussianInt) : ℂ) = I
    simp [GaussianInt.toComplex_def']
  have h : w * (w - 1) * (w + 1) * (w - I) * (w + I) = 0 := calc
    _ = (w ^ 3 - w) * (w ^ 2 - I ^ 2) := by ring
    _ = w ^ 5 - w := by rw [I_sq]; ring
    _ = 0 := sub_eq_zero.mpr hw
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at h
  rcases h with (((rfl | rfl) | rfl) | rfl) | rfl
  · exact GaussianInt.toComplex.range.zero_mem
  · exact GaussianInt.toComplex.range.one_mem
  · exact GaussianInt.toComplex.range.neg_mem GaussianInt.toComplex.range.one_mem
  · exact hi
  · exact GaussianInt.toComplex.range.neg_mem hi

/-- **The trace of a complex operator equal to its fifth power is a Gaussian integer.**
If $T$ is an endomorphism of a finite-dimensional complex vector space with $T^5=T$, then
$\operatorname{tr}(T)\in\mathbb Z[i]$.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer,
[§8D, exercise 3, p. 330](https://linear.axler.net/LADR4e.pdf#page=344), for nonzero complex
spaces; the exercise is stated for real or complex spaces (chapter assumptions, p. 297), and
the real case is not covered here. The zero-dimensional case is included here. -/
public theorem exists_gaussianInt_trace_of_pow_five {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : End ℂ V) (hT : T ^ 5 = T) :
    ∃ z : GaussianInt, trace ℂ V T = (z : ℂ) := by
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits T.charpoly)]
  suffices h : T.charpoly.roots.sum ∈ GaussianInt.toComplex.range by
    obtain ⟨z, hz⟩ := RingHom.mem_range.mp h; exact ⟨z, hz.symm⟩
  apply GaussianInt.toComplex.range.multiset_sum_mem
  intro w hw
  have he := (T.hasEigenvalue_iff_isRoot_charpoly w).mpr (Polynomial.isRoot_of_mem_roots hw)
  obtain ⟨v, hv⟩ := he.exists_hasEigenvector
  apply gaussian_of_pow_five
  apply smul_left_injective ℂ hv.2
  exact (hv.pow_apply 5).symm.trans ((DFunLike.congr_fun hT v).trans hv.apply_eq_smul)

end Module.End
