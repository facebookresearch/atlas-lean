/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Norm
import MathlibExt.Analysis.Matrix.NormalSpectralTheorem
import MathlibExt.Analysis.Matrix.TraceEigenvalues
import Mathlib.Tactic.Ring

/-!
# Hoffman–Wielandt spectral matching for normal matrices

The squared moduli of the entries of the change between unitary eigenbases give a doubly
stochastic matrix. The Frobenius error is the corresponding average assignment cost, so a
permutation achieves at most this cost. Neither spectrum needs an ordering on the complex plane.
-/

public section

open scoped Matrix.Norms.Frobenius
open Finset

namespace Matrix

variable {n : Type*} [DecidableEq n] [Fintype n]

omit [DecidableEq n] in
private theorem perm_of_equal_multisets (f g : n → ℂ) (h : univ.val.map f = univ.val.map g) :
    ∃ e : Equiv.Perm n, ∀ i, g (e i) = f i := by
  classical
  have hc (z : ℂ) : Fintype.card {i // f i = z} = Fintype.card {i // g i = z} := by
    have hh := congrArg (Multiset.count z) h
    simp only [Fintype.card_subtype, Multiset.count_map, ← filter_val, ← card_def] at *
    simpa only [eq_comm] using hh
  let e (z : ℂ) := Fintype.equivOfCardEq (hc z)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

omit [DecidableEq n] in
private lemma gram_diag_normSq (M : Matrix n n ℂ) (i : n) :
    (star M * M) i i = ↑(∑ k, Complex.normSq (M k i)) := by
  simp [Matrix.mul_apply, Matrix.star_apply, Complex.normSq_eq_conj_mul_self]

private lemma normSq_mem_doublyStochastic (W : Matrix n n ℂ) (hw : W ∈ unitaryGroup n ℂ) :
    (Matrix.of fun i j => Complex.normSq (W i j)) ∈ doublyStochastic ℝ n := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun _ _ => Complex.normSq_nonneg _, ?_, ?_⟩
  · intro i
    have h := gram_diag_normSq (star W) i
    rw [star_star, mem_unitaryGroup_iff.mp hw] at h
    apply Complex.ofReal_injective
    simpa [Matrix.star_apply, ← Complex.ofReal_sum] using h.symm
  · intro j
    have h := gram_diag_normSq W j
    rw [mem_unitaryGroup_iff'.mp hw] at h
    apply Complex.ofReal_injective
    simpa using h.symm

private lemma frob_sq_eq_sum_normSq (M : Matrix n n ℂ) :
    ‖M‖ ^ 2 = ∑ i, ∑ j, Complex.normSq (M i j) := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Complex.sq_norm]
  exact Real.sq_sqrt (sum_nonneg fun i _ => sum_nonneg fun j _ => Complex.normSq_nonneg (M i j))

private lemma trace_gram_eq_frob_sq (M : Matrix n n ℂ) : (star M * M).trace = ↑(‖M‖ ^ 2) := by
  simp only [trace, diag_apply, gram_diag_normSq, frob_sq_eq_sum_normSq, Complex.ofReal_sum]
  rw [Finset.sum_comm]

private lemma frob_sq_change_unitary (M U V : Matrix n n ℂ) (hu : U ∈ unitaryGroup n ℂ)
    (hv : V ∈ unitaryGroup n ℂ) : ‖star U * M * V‖ ^ 2 = ‖M‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← trace_gram_eq_frob_sq, ← trace_gram_eq_frob_sq]
  have he : star (star U * M * V) * (star U * M * V) = star V * (star M * M) * V := by
    simp only [star_mul, star_star, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U (star U), mem_unitaryGroup_iff.mp hu, Matrix.one_mul]
  rw [he, trace_mul_cycle, mem_unitaryGroup_iff.mp hv, Matrix.one_mul]

private lemma roots_of_unitary_diagonal (A U : Matrix n n ℂ) (d : n → ℂ)
    (hu : U ∈ unitaryGroup n ℂ) (hd : star U * A * U = diagonal d) :
    univ.val.map d = A.charpoly.roots := by
  have he : (diagonal d).charpoly = A.charpoly := by
    rw [← hd, charpoly_mul_comm, ← Matrix.mul_assoc U (star U), mem_unitaryGroup_iff.mp hu, one_mul]
  rw [← he, charpoly_diagonal, Polynomial.roots_prod _ _
    (by simp [prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
  simp

/-- **Hoffman–Wielandt inequality for complex normal matrices.** Given any enumerations of the
spectra of two complex normal matrices $A$ and $B$, counting algebraic multiplicity, some
permutation $\sigma$ satisfies $\sum_i |a_i-b_{\sigma(i)}|^2\le\|A-B\|_F^2$.

Source: D. Chafaï, *The Hoffman-Wielandt inequality* (3 December 2011), the displayed
inequality following the definition of the Frobenius norm and the proof immediately after it
(https://djalil.chafai.net/blog/2011/12/03/the-hoffman-wielandt-inequality/). This is the
normal-matrix theorem of A. J. Hoffman and H. W. Wielandt, *The variation of the spectrum of a
normal matrix*, Duke Math. J. 20 (1953), 37–39 (https://doi.org/10.1215/S0012-7094-53-02004-3).
The formulation with arbitrary finite labels, including an empty index set, is derived here. -/
theorem hoffman_wielandt_normal (A B : Matrix n n ℂ) (hA : IsStarNormal A) (hB : IsStarNormal B)
    (a b : n → ℂ) (ha : univ.val.map a = A.charpoly.roots)
    (hb : univ.val.map b = B.charpoly.roots) :
    ∃ σ : Equiv.Perm n, ∑ i, ‖a i - b (σ i)‖ ^ 2 ≤ ‖A - B‖ ^ 2 := by
  obtain ⟨U, hu, d, hU⟩ := exists_unitary_diagonal_of_isStarNormal hA
  obtain ⟨V, hv, e, hV⟩ := exists_unitary_diagonal_of_isStarNormal hB
  let W := star U * V
  have hw : W ∈ unitaryGroup n ℂ := mul_mem (Unitary.star_mem hu) hv
  have hid : star U * (A - B) * V = diagonal d * W - W * diagonal e := by
    dsimp [W]; rw [← hU, ← hV, Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U (star U), mem_unitaryGroup_iff.mp hu, Matrix.one_mul,
      ← Matrix.mul_assoc V (star V), mem_unitaryGroup_iff.mp hv, Matrix.one_mul]
  have hcost : (∑ i, ∑ j, Complex.normSq (W i j) * ‖d i - e j‖ ^ 2) = ‖A - B‖ ^ 2 := by
    rw [← frob_sq_change_unitary (A - B) U V hu hv, frob_sq_eq_sum_normSq, hid]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    have hentry : (diagonal d * W - W * diagonal e) i j = W i j * (d i - e j) := by
      change (diagonal d * W) i j - (W * diagonal e) i j = _
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
    rw [hentry, Complex.normSq_mul, Complex.sq_norm]
  obtain ⟨τ, hτ⟩ := MetaMathlibExt.exists_perm_sum_le_of_mem_doublyStochastic
    (normSq_mem_doublyStochastic W hw) (fun i j => ‖d i - e j‖ ^ 2)
  change ∑ i, ‖d i - e (τ i)‖ ^ 2 ≤ ∑ i, ∑ j, ‖d i - e j‖ ^ 2 * Complex.normSq (W i j) at hτ
  simp_rw [mul_comm (‖_ - _‖ ^ 2) (Complex.normSq _)] at hτ
  rw [hcost] at hτ
  -- Transport the assignment back to the two caller-supplied enumerations, including ties.
  obtain ⟨l, hl⟩ := perm_of_equal_multisets a d
    (ha.trans (roots_of_unitary_diagonal A U d hu hU).symm)
  obtain ⟨r, hr⟩ := perm_of_equal_multisets e b
    ((roots_of_unitary_diagonal B V e hv hV).trans hb.symm)
  refine ⟨(l.trans τ).trans r, ?_⟩
  simp only [Equiv.trans_apply, hr, ← hl]
  exact (Equiv.sum_comp l (fun i => ‖d i - e (τ i)‖ ^ 2)).trans_le hτ

end Matrix
