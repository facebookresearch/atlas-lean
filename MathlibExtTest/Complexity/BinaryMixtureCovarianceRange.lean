/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BinaryMixtureCovarianceRange
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    (x y : I → Set.Icc (0:ℝ) 1) (i j : I) (hx : x i<x j) (hy : y j<y i) :
    ∃ p : I → ℝ,(∀ k,0≤p k) ∧ (∑ k,p k)=1 ∧
      (∑ k,p k*((x k:ℝ)*y k))<(∑ k,p k*x k)*(∑ k,p k*y k) := by
  obtain ⟨_,_,_,_,_,_,_,sign⟩ := binary_mixture_covariance_range x y
  by_contra! no; have h := sign.mp (fun p law => sub_nonneg.mpr (no p law.1 law.2)) i j
  exact (mul_neg_of_neg_of_pos (sub_neg.mpr (show (x i:ℝ)<x j from hx))
    (sub_pos.mpr (show (y j:ℝ)<y i from hy))).not_ge h
