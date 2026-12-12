/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Orthonormal families close to a Hilbert basis

If $(e_i)$ is a Hilbert basis and $(f_i)$ an orthonormal family with
$\sum_i\|e_i-f_i\|^2<1$, then $(f_i)$ is also a Hilbert basis. A unit vector $x$ orthogonal to
every $f_i$ would satisfy $|\langle e_i,x\rangle|=|\langle e_i-f_i,x\rangle|\le\|e_i-f_i\|$, and
Parseval's identity would give $1=\sum_i|\langle e_i,x\rangle|^2<1$.
-/

public section

open scoped InnerProductSpace

namespace OrthonormalBasisPerturbation

variable {ι 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- **An orthonormal family square-close to a Hilbert basis is a Hilbert basis.** Let $(e_i)$ be
a Hilbert basis of a Hilbert space and $(f_i)$ an orthonormal family with
$\sum_i\|e_i-f_i\|^2<1$. Then $(f_i)$ is a Hilbert basis.

Source: proved here. This generalizes Exercise 19.11 of Richard F. Bass, *Real Analysis for
Graduate Students*, version 5.0, p. 216, from $\sum_i\|e_i-f_i\|<1$ to the square-summable
condition, following the argument of Bass's hint on p. 453. -/
theorem exists_hilbertBasis_of_tsum_norm_sub_sq_lt_one (e : HilbertBasis ι 𝕜 E) {f : ι → E}
    (hf : Orthonormal 𝕜 f) (hs : Summable fun i ↦ ‖e i - f i‖ ^ 2)
    (hlt : ∑' i, ‖e i - f i‖ ^ 2 < 1) : ∃ b : HilbertBasis ι 𝕜 E, ⇑b = f := by
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot hf ?_, HilbertBasis.coe_mkOfOrthogonalEqBot hf _⟩
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hfx : ∀ i, ⟪f i, x⟫_𝕜 = 0 := fun i ↦
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self i)) hx
  -- Parseval's identity for `x` in the basis `e`
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hpars : ‖x‖ ^ 2 = ∑' i, ‖⟪e i, x⟫_𝕜‖ ^ 2 := by
    have := lp.norm_rpow_eq_tsum h2 (e.repr x)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
      HilbertBasis.repr_apply_apply] at this
    exact this
  have hsum : Summable fun i ↦ ‖⟪e i, x⟫_𝕜‖ ^ 2 := by
    have := (lp.memℓp (e.repr x)).summable h2
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, HilbertBasis.repr_apply_apply] using this
  have hle : ∀ i, ‖⟪e i, x⟫_𝕜‖ ^ 2 ≤ ‖e i - f i‖ ^ 2 * ‖x‖ ^ 2 := by
    intro i
    have : ⟪e i, x⟫_𝕜 = ⟪e i - f i, x⟫_𝕜 := by rw [inner_sub_left, hfx i, sub_zero]
    rw [this, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  have htot : ‖x‖ ^ 2 ≤ (∑' i, ‖e i - f i‖ ^ 2) * ‖x‖ ^ 2 := by
    calc ‖x‖ ^ 2 = ∑' i, ‖⟪e i, x⟫_𝕜‖ ^ 2 := hpars
      _ ≤ ∑' i, ‖e i - f i‖ ^ 2 * ‖x‖ ^ 2 := hsum.tsum_le_tsum hle (hs.mul_right _)
      _ = _ := tsum_mul_right
  by_contra hx0
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  nlinarith

/-- **An orthonormal family close to a Hilbert basis is a Hilbert basis.** Let $(e_i)$ be a
Hilbert basis of a Hilbert space and $(f_i)$ an orthonormal family with $\sum_i\|e_i-f_i\|<1$.
Then $(f_i)$ is a Hilbert basis.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 19.11, p. 216, https://bass.math.uconn.edu/, for an orthonormal basis $(e_n)$ of a
separable Hilbert space; the hint on p. 453 gives the argument. The statement for arbitrary index
sets is derived here. -/
theorem exists_hilbertBasis_of_tsum_norm_sub_lt_one (e : HilbertBasis ι 𝕜 E) {f : ι → E}
    (hf : Orthonormal 𝕜 f) (hs : Summable fun i ↦ ‖e i - f i‖)
    (hlt : ∑' i, ‖e i - f i‖ < 1) : ∃ b : HilbertBasis ι 𝕜 E, ⇑b = f := by
  have hle1 : ∀ i, ‖e i - f i‖ ≤ 1 := fun i ↦
    (hs.le_tsum i fun j _ ↦ norm_nonneg _).trans hlt.le
  have hsq : ∀ i, ‖e i - f i‖ ^ 2 ≤ ‖e i - f i‖ := fun i ↦ by
    rw [sq]; exact mul_le_of_le_one_left (norm_nonneg _) (hle1 i)
  have hs2 : Summable fun i ↦ ‖e i - f i‖ ^ 2 :=
    hs.of_nonneg_of_le (fun _ ↦ by positivity) hsq
  exact exists_hilbertBasis_of_tsum_norm_sub_sq_lt_one e hf hs2
    ((hs2.tsum_le_tsum hsq hs).trans_lt hlt)

end OrthonormalBasisPerturbation
