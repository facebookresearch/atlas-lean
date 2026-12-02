/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.BerksonFiniteSelection
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Single-disease groups with equal selective rates are compared validly

For a group whose diseases other than `c` are exactly the singleton `{e}`, the admitted
frequency of `c` collapses to a closed form (`hospitalFrequency_singleton_eq`) in which the
population weight of the other diagnoses cancels: it depends on `e` only through `t e`. Hence
two such groups with `t d = t r` give equal frequencies
(`hospitalFrequency_eq_of_equal_rates`).

## References

* J. Berkson, "Limitations of the application of fourfold table analysis to hospital data",
  Biometrics Bull. 2 (1946) 47–53; reprinted Int. J. Epidemiol. 43 (2014) 511–515.
-/

namespace WantedExt.Biology.StatisticalGenetics.BerksonBiasWanted

open Filter Topology
open Domains.Biology.StatisticalGenetics.BerksonFiniteSelection
  (diseaseSetProb hospitalMass hospitalFrequency hospitalFrequency_eq_sum_erase)

/-- The admitted frequency of `c` in the group whose other diseases are exactly `{e}` equals
`(p c * A) / (p c * A + (1 - p c) * B)` with `A = 1 - t c * (t₀ * t e)` and
`B = 1 - t₀ * t e`: the pair formula sums over the single set `{e}`, and the nonzero population
weight of the other diagnoses cancels. -/
private theorem hospitalFrequency_singleton_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p t : ι → ℝ) (t₀ : ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)
    (c e : ι) (hce : c ≠ e) :
    hospitalFrequency p t₀ t (fun S => S.erase c = {e}) c =
      (p c * (1 - t c * (t₀ * t e))) /
        (p c * (1 - t c * (t₀ * t e)) + (1 - p c) * (1 - t₀ * t e)) := by
  have hmem : c ∉ ({e} : Finset ι) := by
    simpa only [Finset.mem_singleton] using hce
  have hset : Finset.univ.filter (fun S : Finset ι => S = {e} ∧ c ∉ S) = {{e}} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, h.symm ▸ hmem⟩⟩
  have hW : p e * ∏ i ∈ ({e} : Finset ι)ᶜ.erase c, (1 - p i) ≠ 0 := by
    refine mul_ne_zero (hp0 e).ne' ?_
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact (sub_pos.mpr (hp1 i)).ne'
  rw [hospitalFrequency_eq_sum_erase p t t₀ c (fun S => S = {e})]
  simp only [hset, Finset.sum_singleton, Finset.prod_singleton]
  have e1 : p c * (p e * ∏ i ∈ ({e} : Finset ι)ᶜ.erase c, (1 - p i)) * (1 - t c * (t₀ * t e)) =
      (p e * ∏ i ∈ ({e} : Finset ι)ᶜ.erase c, (1 - p i)) * (p c * (1 - t c * (t₀ * t e))) := by
    ring
  have e2 : p c * (p e * ∏ i ∈ ({e} : Finset ι)ᶜ.erase c, (1 - p i)) * (1 - t c * (t₀ * t e)) +
        (1 - p c) * (p e * ∏ i ∈ ({e} : Finset ι)ᶜ.erase c, (1 - p i)) * (1 - t₀ * t e) =
      (p e * ∏ i ∈ ({e} : Finset ι)ᶜ.erase c, (1 - p i)) *
        (p c * (1 - t c * (t₀ * t e)) + (1 - p c) * (1 - t₀ * t e)) := by
    ring
  rw [e2, e1, mul_div_mul_left _ _ hW]

-- Frozen statement keeps model bounds and positivity hypotheses the identity does not need.
set_option linter.unusedVariables false in
/-- **Single-disease groups with equal selective rates are compared validly** (Berkson 1946). Under
the independent population disease law (`diseaseSetProb`), let the diseases occur independently
with incidences `p_i ∈ (0, 1)` and probabilities `t_i ∈ [0, 1]` of not triggering admission, let
`t₀ ∈ (0, 1]`, and let `c`, `d`, `r` be three distinct diseases with `t_d = t_r`. Suppose both
groups have positive admitted mass: the admitted persons whose diseases other than `c` are
exactly `{d}`, and those whose diseases other than `c` are exactly `{r}`. Then the frequency of
`c` among the first group equals its frequency among the second.

Source: Berkson (1946), comment on valid comparisons. -/
public theorem hospitalFrequency_eq_of_equal_rates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p t : ι → ℝ) (t₀ : ℝ)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1)
    (ht₀ : 0 < t₀) (ht₀' : t₀ ≤ 1) (c d r : ι) (hcd : c ≠ d) (hcr : c ≠ r) (hdr : d ≠ r)
    (heq : t d = t r)
    (hposd : 0 < ∑ S ∈ Finset.univ.filter (fun S => S.erase c = {d}), hospitalMass p t₀ t S)
    (hposr : 0 < ∑ S ∈ Finset.univ.filter (fun S => S.erase c = {r}), hospitalMass p t₀ t S) :
    hospitalFrequency p t₀ t (fun S => S.erase c = {d}) c =
      hospitalFrequency p t₀ t (fun S => S.erase c = {r}) c := by
  rw [hospitalFrequency_singleton_eq p t t₀ hp0 hp1 c d hcd,
    hospitalFrequency_singleton_eq p t t₀ hp0 hp1 c r hcr, heq]

end WantedExt.Biology.StatisticalGenetics.BerksonBiasWanted
