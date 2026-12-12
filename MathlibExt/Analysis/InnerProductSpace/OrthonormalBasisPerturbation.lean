/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
import MathlibExt.Analysis.InnerProductSpace.RieszBasisStability

/-!
# Orthonormal families close to a Hilbert basis

A square-summable perturbation of total squared size less than one gives a Riesz basis by
Paley–Wiener stability. Its span is dense, so orthonormality upgrades it to a Hilbert basis.
-/

public section

open scoped InnerProductSpace

namespace OrthonormalBasisPerturbation

variable {ι 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- **An orthonormal family square-close to a Hilbert basis is a Hilbert basis.** Let $(e_i)$ be
a Hilbert basis of a Hilbert space and $(f_i)$ an orthonormal family with
$\sum_i\|e_i-f_i\|^2<1$. Then $(f_i)$ is a Hilbert basis.

Source: the unsquared perturbation criterion is posed in Richard F. Bass, *Real Analysis for
Graduate Students*, version 5.0, Exercise 19.11, p. 216, https://bass.math.uconn.edu/. The
hint on p. 453 uses orthogonality and Parseval’s identity. The square-sum version for an
arbitrary index set is a corollary of Paley–Wiener stability, not a statement of that exercise. -/
theorem exists_hilbertBasis_of_tsum_norm_sub_sq_lt_one (e : HilbertBasis ι 𝕜 E) {f : ι → E}
    (hf : Orthonormal 𝕜 f) (hs : Summable fun i ↦ ‖e i - f i‖ ^ 2)
    (hlt : ∑' i, ‖e i - f i‖ ^ 2 < 1) : ∃ b : HilbertBasis ι 𝕜 E, ⇑b = f := by
  have hr :=
    MathlibExt.Analysis.InnerProductSpace.RieszBasisStability.isRieszBasis_of_tsum_norm_sq_lt_one
      e f (by simpa only [norm_sub_rev (f _) (e _)] using hs)
      (by simpa only [norm_sub_rev (f _) (e _)] using hlt)
  exact ⟨HilbertBasis.mk hf hr.dense_span.ge, HilbertBasis.coe_mk hf _⟩

/-- **An orthonormal family close to a Hilbert basis is a Hilbert basis.** Let $(e_i)$ be a
Hilbert basis of a Hilbert space and $(f_i)$ an orthonormal family with $\sum_i\|e_i-f_i\|<1$.
Then $(f_i)$ is a Hilbert basis.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 19.11, p. 216, https://bass.math.uconn.edu/, for an orthonormal basis $(e_n)$ of a
separable Hilbert space. Bass's hint on p. 453 argues by orthogonality and Parseval's identity;
here the statement is instead deduced from the square-sum version, and arbitrary index sets are
derived here. -/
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
