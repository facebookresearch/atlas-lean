/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.AdditiveByAdditiveEpistasis
import Mathlib.Tactic.NormNum

/-!
# Tests for additive-by-additive epistasis

Concrete instances of
`WantedExt.Biology.AdditiveByAdditiveEpistasisWanted.additiveByAdditiveEpistasis_eq`
exercise interior variance decomposition, positive genetic variance, all four fixation
limits at interior and fixed frequencies, balanced loci, rational examples, independent
uniform averaging, the finite neutral cutoff, and all three asymptotic conclusions.
-/

namespace DomainsTest.Biology.AdditiveByAdditiveEpistasis

open Filter
open scoped Topology
open WantedExt.Biology.AdditiveByAdditiveEpistasisWanted
open MathlibExt.Biology.StatisticalGenetics.FisherDecomposition
open WantedExt.Biology.ExpectedAdditiveFractionWanted
  (uniformExpectation neutralExpectation neutralNormalizer neutralCutoff)

example :
    meanValue (haplotypeFreq (1 / 3) (2 / 5)) (epistaticValue 2) = 32 / 15 ∧
    additiveVariance 2 (1 / 3) (2 / 5) = 64 / 225 ∧
    interactionVariance 2 (1 / 3) (2 / 5) = 64 / 75 ∧
    geneticVariance 2 (1 / 3) (2 / 5) = 256 / 225 ∧
    geneticVariance 2 (1 / 3) (2 / 5) =
      additiveVariance 2 (1 / 3) (2 / 5) + interactionVariance 2 (1 / 3) (2 / 5) ∧
    0 < geneticVariance 2 (1 / 3) (2 / 5) ∧
    additiveFraction 2 (1 / 3) (2 / 5) = 1 / 4 := by
  have h := (additiveByAdditiveEpistasis_eq 2 (by norm_num)).1
    (1 / 3) (2 / 5) (by norm_num) (by norm_num)
  have hf := h.2.2.2.2.2 (by norm_num)
  norm_num at h hf
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hf.1, hf.2⟩

example :
    additiveFraction 2 (1 / 2) (1 / 2) = 0 ∧
    interactionVariance 2 (1 / 2) (1 / 2) = geneticVariance 2 (1 / 2) (1 / 2) :=
  (additiveByAdditiveEpistasis_eq 2 (by norm_num)).2.1

example :
    Tendsto (fun p => additiveFraction 2 p (1 / 3)) (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 1) ∧
    Tendsto (fun p => additiveFraction 2 p (1 / 3)) (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 1) ∧
    Tendsto (fun q => additiveFraction 2 (1 / 3) q) (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 1) ∧
    Tendsto (fun q => additiveFraction 2 (1 / 3) q) (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 1) :=
  (additiveByAdditiveEpistasis_eq 2 (by norm_num)).2.2.1 (1 / 3) (by norm_num)

example :
    Tendsto (fun p => additiveFraction 2 p 0) (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 1) ∧
    Tendsto (fun p => additiveFraction 2 p 0) (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 1) ∧
    Tendsto (fun q => additiveFraction 2 0 q) (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 1) ∧
    Tendsto (fun q => additiveFraction 2 0 q) (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 1) :=
  (additiveByAdditiveEpistasis_eq 2 (by norm_num)).2.2.1 0 (by norm_num)

example :
    Tendsto (fun p => additiveFraction 2 p 1) (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 1) ∧
    Tendsto (fun p => additiveFraction 2 p 1) (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 1) ∧
    Tendsto (fun q => additiveFraction 2 1 q) (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 1) ∧
    Tendsto (fun q => additiveFraction 2 1 q) (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 1) :=
  (additiveByAdditiveEpistasis_eq 2 (by norm_num)).2.2.1 1 (by norm_num)

example :
    additiveFraction 2 (1 / 10) (1 / 10) = 64 / 73 ∧
    additiveFraction 2 (1 / 5) (1 / 5) = 9 / 13 ∧
    additiveFraction 2 (3 / 10) (3 / 10) = 16 / 37 ∧
    additiveFraction 2 (2 / 5) (2 / 5) = 1 / 7 := by
  rcases additiveByAdditiveEpistasis_eq 2 (by norm_num) with
    ⟨_, _, _, h1, h2, h3, h4, _⟩
  exact ⟨h1, h2, h3, h4⟩

example :
    jointExpectation uniformExpectation (additiveVariance 2) = 8 / 9 ∧
    jointExpectation uniformExpectation (interactionVariance 2) = 4 / 9 ∧
    jointExpectation uniformExpectation (geneticVariance 2) = 4 / 3 ∧
    expectedAdditiveFraction uniformExpectation 2 = 2 / 3 := by
  rcases additiveByAdditiveEpistasis_eq 2 (by norm_num) with
    ⟨_, _, _, _, _, _, _, ha, hi, hg, hf, _⟩
  norm_num at ha hi hg
  exact ⟨ha, hi, hg, hf⟩

example :
    let K := Real.log 3
    jointExpectation (neutralExpectation 2) (additiveVariance 2) =
      4 * (1 / K - 4 * ((1 / 2) / K) ^ 2) ∧
    jointExpectation (neutralExpectation 2) (interactionVariance 2) =
      4 * ((1 / 2) / K) ^ 2 ∧
    jointExpectation (neutralExpectation 2) (geneticVariance 2) =
      4 * (1 / K - 3 * ((1 / 2) / K) ^ 2) ∧
    expectedAdditiveFraction (neutralExpectation 2) 2 =
      (2 - 2 / K) / (2 - (3 / 2) / K) := by
  rcases additiveByAdditiveEpistasis_eq 2 (by norm_num) with
    ⟨_, _, _, _, _, _, _, _, _, _, _, hn, _⟩
  have h := hn 2 (by norm_num)
  norm_num [neutralNormalizer, neutralCutoff] at h ⊢
  exact h

example :
    Tendsto (fun N : ℕ => neutralNormalizer N / Real.log (2 * (N : ℝ)))
      atTop (𝓝 (1 : ℝ)) ∧
    Tendsto (fun N : ℕ => neutralNormalizer N *
      (expectedAdditiveFraction (neutralExpectation N) 2 -
        (2 - 4 / neutralNormalizer N) / (2 - 3 / neutralNormalizer N)))
      atTop (𝓝 (0 : ℝ)) ∧
    Tendsto (fun N : ℕ => expectedAdditiveFraction (neutralExpectation N) 2)
      atTop (𝓝 (1 : ℝ)) := by
  rcases additiveByAdditiveEpistasis_eq 2 (by norm_num) with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, hn, he, hl⟩
  exact ⟨hn, he, hl⟩

end DomainsTest.Biology.AdditiveByAdditiveEpistasis
