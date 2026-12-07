/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.ThreeRegimeDosing
import Mathlib.Tactic.NormNum

/-!
# Concrete tests for three-regime dosing

These tests specialize pointwise minimization at positive weights and bound two.
They exercise zero, interior, and upper-bound doses in both treatment channels,
including interior stationarity, strict Legendre positivity, and local uniqueness.

Sources: Bereket Sitotaw Kidane, Md Samiul Haque Motayed, and Shuo Wang,
"Optimal chemo–immunotherapy scheduling: A hybrid QPSO–SQP approach with
Michaelis–Menten pharmacodynamics", Discrete and Continuous Dynamical Systems - B
38 (2026), 280–302, https://doi.org/10.3934/dcdsb.2026072;
arXiv:2609.11213, https://doi.org/10.48550/arXiv.2609.11213,
Section 2 (model), Section 3, Proposition 1, Appendix A (adjoints), and
Appendix B (interior arcs). Locators refer to the arXiv version.
-/

namespace DomainsTest.Biology.ThreeRegimeDosing

open Domains.Biology.CancerGenomics.ThreeRegimeDosing
open Domains.Biology.ThreeRegimeDosing

example :
    IsMinOn (hamiltonian 3 1 1 0 (-4))
      ((Set.Icc 0 2) ×ˢ (Set.Icc 0 2)) (0, 1) ∧
    HasDerivAt (channelObjective 1 (-4)) 0 1 ∧
    0 < deriv (deriv (channelObjective 1 (-4))) 1 := by
  have h := three_regime_pointwise_minimizers
    3 1 1 0 0 0 1 1 1 0 (-4) 0 2 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  have hi := h.2.1.2.2.2.1 (by norm_num)
  have hs : Real.sqrt (4 : ℝ) = 2 := by
    convert Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ)) using 1
    norm_num
  have hmin := h.2.2.2
  have hder := hi.2.2.1
  have hsecond := hi.2.2.2.1
  norm_num [optimalDose, hs] at hmin hder hsecond
  exact ⟨by simpa using hmin, hder, hsecond⟩

example :
    IsMinOn (hamiltonian 3 1 1 (-10) 0)
      ((Set.Icc 0 2) ×ˢ (Set.Icc 0 2)) (2, 0) := by
  have h := three_regime_pointwise_minimizers
    3 1 1 10 0 0 0 1 1 1 1 0 2 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  have hmin := h.2.2.2
  norm_num [optimalDose] at hmin
  simpa using hmin

example :
    IsMinOn (hamiltonian 3 1 1 (-4) (-10))
      ((Set.Icc 0 2) ×ˢ (Set.Icc 0 2)) (1, 2) ∧
    ∀ q ∈ Set.Icc (0 : ℝ) 2,
      IsLocalMinOn (channelObjective 1 (-4)) (Set.Icc 0 2) q → q = 1 := by
  have h := three_regime_pointwise_minimizers
    3 1 1 4 0 0 (-10) 1 1 1 1 0 2 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  have hi := h.1.2.2.2.1 (by norm_num)
  have hs : Real.sqrt (4 : ℝ) = 2 := by
    convert Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ)) using 1
    norm_num
  have hmin := h.2.2.2
  have hunique := hi.2.2.2.2.2
  norm_num [optimalDose, hs] at hmin hunique
  exact ⟨by simpa using hmin, fun q hq => hunique q hq.1 hq.2⟩

end DomainsTest.Biology.ThreeRegimeDosing
