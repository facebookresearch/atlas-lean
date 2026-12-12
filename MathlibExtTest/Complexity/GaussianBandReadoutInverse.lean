/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianBandReadoutInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open ProbabilityTheory Set

example {I : Type*} [Fintype I] (x w : Bool → I → ℝ) (nw : ∀ j i, 0 ≤ w j i)
    (one : ∀ j, (∑ i, w j i) = 1) (l u : Bool → ℝ) (bnd : ∀ j i, x j i ∈ Icc (l j) (u j))
    (sep : u false < l true) (a b c d R : ℝ)
    (arg : ∀ j i, |a+b*x j i| ≤ R ∧ |c+d*x j i| ≤ R) (distinct : b ≠ d) :
    ∃ j, (∑ i, w j i*cdf (gaussianReal 0 1) (a+b*x j i)) ≠
      ∑ i, w j i*cdf (gaussianReal 0 1) (c+d*x j i) := by
  by_contra! same
  have cert := gaussian_band_readout_inverse x w nw one l u bnd sep a b c d R arg
  exact distinct ((cert.2.2.mp same).2)
