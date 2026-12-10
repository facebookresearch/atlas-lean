/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.FrequencySpectrumDiscovery
import Mathlib.Tactic.NormNum

/-!
# Tests for the frequency spectrum and discovery curve

A histogram with two sites of frequency `1/4` and one of frequency `3/4` exercises the
spectrum, discovery, increments, shape, limit and moment formulas. Moment matching and
non-identifiability are tested through corollaries of the main theorem.

Source: J. Zou, G. Valiant, P. Valiant, K. Karczewski, S. O. Chan, K. Samocha, M. Lek,
S. Sunyaev, M. Daly and D. G. MacArthur, "Quantifying unobserved protein-coding variants
in human populations provides a roadmap for large-scale sequencing projects", Nature
Communications 7 (2016), 13293, https://doi.org/10.1038/ncomms13293, Methods, "UnseenEst
algorithm".
-/

open Finset
open MathlibExt.Biology.CancerGenomics.DetectionPower
open WantedExt.Biology.StatisticalGenetics.FrequencySpectrumDiscoveryWanted

namespace DomainsTest.Biology.StatisticalGenetics.FrequencySpectrumDiscovery

private noncomputable def frequencies : Finset ℝ := {1 / 4, 3 / 4}

private noncomputable def multiplicities (x : ℝ) : ℕ :=
  if x = 1 / 4 then 2 else if x = 3 / 4 then 1 else 0

private theorem frequencies_valid : ∀ x ∈ frequencies, 0 < x ∧ x ≤ 1 := by
  intro x hx
  simp only [frequencies, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl <;> norm_num

private theorem multiplicities_supported : ∀ x ∉ frequencies, multiplicities x = 0 := by
  intro x hx
  simp only [frequencies, mem_insert, mem_singleton, not_or] at hx
  simp only [multiplicities, hx.1, hx.2, ite_false]

example : expectSpectrum frequencies multiplicities 2
    (fun c => (spectrumCount frequencies multiplicities c 1 : ℝ)) = 9 / 8 := by
  have he := (expectedSpectrum_discoveryCurve frequencies multiplicities
    frequencies_valid multiplicities_supported).1 2 1 (by decide) (by decide)
  have hv : (∑ x ∈ frequencies, (multiplicities x : ℝ) * binomPmf 2 x 1) = 9 / 8 := by
    norm_num [frequencies, multiplicities, binomPmf]
  exact he.trans hv

example : expectSpectrum frequencies multiplicities 2
    (fun c => (spectrumCount frequencies multiplicities c 2 : ℝ)) = 11 / 16 := by
  have he := (expectedSpectrum_discoveryCurve frequencies multiplicities
    frequencies_valid multiplicities_supported).1 2 2 (by decide) (by decide)
  have hv : (∑ x ∈ frequencies, (multiplicities x : ℝ) * binomPmf 2 x 2) = 11 / 16 := by
    norm_num [frequencies, multiplicities, binomPmf]
  exact he.trans hv

example : expectSpectrum frequencies multiplicities 2
    (fun c => (distinctCount frequencies multiplicities c : ℝ)) = 29 / 16 := by
  have he := (expectedSpectrum_discoveryCurve frequencies multiplicities
    frequencies_valid multiplicities_supported).2.1 2
  have hd : discovery frequencies multiplicities 2 = 29 / 16 := by
    norm_num [discovery, frequencies, multiplicities]
  exact he.trans hd

example : discovery frequencies multiplicities 2 - discovery frequencies multiplicities 1 =
    9 / 16 ∧ expectSpectrum frequencies multiplicities 2
      (fun c => (spectrumCount frequencies multiplicities c 1 : ℝ)) / 2 = 9 / 16 := by
  have he := (expectedSpectrum_discoveryCurve frequencies multiplicities
    frequencies_valid multiplicities_supported).2.2.1 1
  have hv : (∑ x ∈ frequencies, (multiplicities x : ℝ) * x * (1 - x) ^ 1) = 9 / 16 := by
    norm_num [frequencies, multiplicities]
  have hd : discovery frequencies multiplicities 2 - discovery frequencies multiplicities 1 =
      9 / 16 := by simpa using he.1.trans hv
  have hs := he.2.symm
  norm_num only [Nat.cast_one] at hs
  exact ⟨hd, hs.trans hd⟩

example : discovery frequencies multiplicities 2 ≤ discovery frequencies multiplicities 5 ∧
    discovery frequencies multiplicities 6 - discovery frequencies multiplicities 5 ≤
      discovery frequencies multiplicities 3 - discovery frequencies multiplicities 2 := by
  have he := (expectedSpectrum_discoveryCurve frequencies multiplicities
    frequencies_valid multiplicities_supported).2.2.2.1
  exact ⟨he.1 (by decide), he.2 (by decide)⟩

example : Filter.Tendsto (discovery frequencies multiplicities) Filter.atTop (nhds 3) := by
  have he := (expectedSpectrum_discoveryCurve frequencies multiplicities
    frequencies_valid multiplicities_supported).2.2.2.2.1
  have hc : (∑ x ∈ frequencies, (multiplicities x : ℝ)) = 3 := by
    norm_num [frequencies, multiplicities]
  simpa only [hc] using he

example : expectSpectrum frequencies multiplicities 3
    (fun c => (spectrumCount frequencies multiplicities c 1 : ℝ)) =
      3 * (histMoment frequencies multiplicities 1 -
        2 * histMoment frequencies multiplicities 2 + histMoment frequencies multiplicities 3) := by
  have he := (expectedSpectrum_discoveryCurve frequencies multiplicities
    frequencies_valid multiplicities_supported).2.2.2.2.2.1 3 1 (by decide) (by decide)
  have hv : (3 : ℝ) * ∑ t ∈ range 3, ((2 : ℕ).choose t : ℝ) * (-1) ^ t *
      histMoment frequencies multiplicities (1 + t) =
      3 * (histMoment frequencies multiplicities 1 -
        2 * histMoment frequencies multiplicities 2 + histMoment frequencies multiplicities 3) := by
    simp [sum_range_succ]
    ring
  exact he.trans (by simpa using hv)

example : discovery frequencies multiplicities 3 =
    3 * histMoment frequencies multiplicities 1 -
      3 * histMoment frequencies multiplicities 2 + histMoment frequencies multiplicities 3 := by
  have he := (expectedSpectrum_discoveryCurve frequencies multiplicities
    frequencies_valid multiplicities_supported).2.2.2.2.2.2.1 3
  have hv : (∑ j ∈ Icc 1 3, (-1 : ℝ) ^ (j + 1) * ((3 : ℕ).choose j : ℝ) *
      histMoment frequencies multiplicities j) =
      3 * histMoment frequencies multiplicities 1 -
        3 * histMoment frequencies multiplicities 2 + histMoment frequencies multiplicities 3 := by
    norm_num [show Icc 1 3 = {1, 2, 3} by decide]
    ring
  exact he.trans hv

example (Y : Finset ℝ) (g : ℝ → ℕ) (hY : ∀ x ∈ Y, 0 < x ∧ x ≤ 1)
    (hg : ∀ x ∉ Y, g x = 0)
    (hm : histMoment Y g 1 = 5 / 4 ∧ histMoment Y g 2 = 11 / 16) :
    expectSpectrum Y g 2 (fun c => (spectrumCount Y g c 1 : ℝ)) =
      expectSpectrum frequencies multiplicities 2
        (fun c => (spectrumCount frequencies multiplicities c 1 : ℝ)) := by
  apply (expectedSpectrum_discoveryCurve frequencies multiplicities
    frequencies_valid multiplicities_supported).2.2.2.2.2.2.2.1 Y frequencies g multiplicities
    hY hg frequencies_valid multiplicities_supported 2
  · intro j hj
    have hj' : j = 1 ∨ j = 2 := by have := mem_Icc.mp hj; omega
    rcases hj' with rfl | rfl
    · rw [hm.1]
      norm_num [histMoment, frequencies, multiplicities]
    · rw [hm.2]
      norm_num [histMoment, frequencies, multiplicities]
  · decide
  · decide

example (k : ℕ) : ∃ (Y Z : Finset ℝ) (g q : ℝ → ℕ),
    (∀ x ∈ Y, 0 < x ∧ x ≤ 1) ∧ (∀ x ∉ Y, g x = 0) ∧
    (∀ x ∈ Z, 0 < x ∧ x ≤ 1) ∧ (∀ x ∉ Z, q x = 0) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ k →
      expectSpectrum Y g k (fun c => (spectrumCount Y g c i : ℝ)) =
        expectSpectrum Z q k (fun c => (spectrumCount Z q c i : ℝ))) ∧
    ∃ N : ℕ, k < N ∧ discovery Y g N ≠ discovery Z q N := by
  have he := expectedSpectrum_discoveryCurve frequencies multiplicities
    frequencies_valid multiplicities_supported
  obtain ⟨Y, Z, g, q, hY, hg, hZ, hq, hm, hd⟩ := he.2.2.2.2.2.2.2.2 k
  exact ⟨Y, Z, g, q, hY, hg, hZ, hq,
    he.2.2.2.2.2.2.2.1 Y Z g q hY hg hZ hq k hm, hd⟩

end DomainsTest.Biology.StatisticalGenetics.FrequencySpectrumDiscovery
