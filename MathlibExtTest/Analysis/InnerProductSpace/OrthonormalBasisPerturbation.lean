/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.InnerProductSpace.OrthonormalBasisPerturbation

-- Bass's setting: a sequence close to a Hilbert basis indexed by `ℕ` in a complex Hilbert space.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (e : HilbertBasis ℕ ℂ E) {f : ℕ → E} (hf : Orthonormal ℂ f)
    (hs : Summable fun n ↦ ‖e n - f n‖) (hlt : ∑' n, ‖e n - f n‖ < 1) :
    ∃ b : HilbertBasis ℕ ℂ E, ⇑b = f :=
  OrthonormalBasisPerturbation.exists_hilbertBasis_of_tsum_norm_sub_lt_one e hf hs hlt

-- The square-summable version, applied to the basis itself.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ι : Type*} (e : HilbertBasis ι ℝ E) : ∃ b : HilbertBasis ι ℝ E, ⇑b = ⇑e :=
  OrthonormalBasisPerturbation.exists_hilbertBasis_of_tsum_norm_sub_sq_lt_one e e.orthonormal
    (by simp) (by simp)
