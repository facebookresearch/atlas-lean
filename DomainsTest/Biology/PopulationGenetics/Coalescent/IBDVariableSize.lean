/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.IBDVariableSize
import Mathlib.Tactic.NormNum

/-! # Tests for IBD sharing under a variable population size

* Constant size `2` from the first generation (`G = 0`): the common ancestor is in generation `2`
  with probability `1/4`.
* Size `1` throughout: the common ancestor is in generation `1` with probability `1`, and for all
  `u ≤ v`, `P(u ≤ L ≤ v)` is the integral from `u` to `v` of the Erlang-2 density of rate `1/50`.
* Negative witness: with size `1` in generation `1` and `2` afterwards, the common ancestor is in
  generation `2` with probability `0`, not `1 / N(2) = 1/2`, the value of `(5)` without its prefix
  product.
-/

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.IBDVariableSize

open MeasureTheory ProbabilityTheory Set
open Domains.Biology.PopulationGenetics.Coalescent.IBDSegmentLength
open Domains.Biology.PopulationGenetics.Coalescent.IBDVariableSize

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {C : ℕ → Set Ω} {T : Ω → ℕ} {L : Ω → ℝ}

-- Constant size `2`: `P(g_mrca = 2) = (1/2) (1 - 1/2) = 1/4`.
example (hC : ∀ j, MeasurableSet (C j)) (hind : iIndepSet C P)
    (hCp : ∀ j, 1 ≤ j → P.real (C j) = (2 : ℝ)⁻¹)
    (hT : ∀ ω g, 1 ≤ g → (T ω = g ↔ (∀ j ∈ Finset.Ico 1 g, ω ∉ C j) ∧ ω ∈ C g))
    (hL : HasCondDistrib L (fun ω => (T ω : ℝ)) spanningLengthKernel P) :
    P.real {ω | T ω = 2} = 1 / 4 := by
  rw [(ibdSharing_variableSize (N := fun _ => 2) (Na := 2) (G := 0) (fun _ _ => by norm_num)
    (fun _ _ => rfl) hC hind hCp hT hL).1 2 (by norm_num)]
  norm_num

-- Size `1` throughout: `P(g_mrca = 1) = 1` and `P(u ≤ L ≤ v) = ∫_u^v Erl₂(l; 1/50) dl`.
example (hC : ∀ j, MeasurableSet (C j)) (hind : iIndepSet C P)
    (hCp : ∀ j, 1 ≤ j → P.real (C j) = (1 : ℝ)⁻¹)
    (hT : ∀ ω g, 1 ≤ g → (T ω = g ↔ (∀ j ∈ Finset.Ico 1 g, ω ∉ C j) ∧ ω ∈ C g))
    (hL : HasCondDistrib L (fun ω => (T ω : ℝ)) spanningLengthKernel P) (u v : ℝ) (huv : u ≤ v) :
    P.real {ω | T ω = 1} = 1 ∧
      P.real (L ⁻¹' Icc u v) = ∫ l in u..v, gammaPDFReal 2 (1 / 50) l := by
  have h := ibdSharing_variableSize (N := fun _ => 1) (Na := 1) (G := 0) (fun _ _ => le_rfl)
    (fun _ _ => rfl) hC hind hCp hT hL
  refine ⟨by rw [h.1 1 le_rfl]; norm_num, ?_⟩
  rw [h.2 u v huv, tsum_eq_single 0 fun k hk => by rw [inv_one, sub_self, zero_pow hk, zero_mul]]
  norm_num

-- Negative witness: size `1` in generation `1` and `2` afterwards gives `P(g_mrca = 2) = 0`,
-- not `1 / N(2) = 1/2`.
example (hC : ∀ j, MeasurableSet (C j)) (hind : iIndepSet C P)
    (hCp : ∀ j, 1 ≤ j → P.real (C j) = (if j = 1 then (1 : ℝ) else 2)⁻¹)
    (hT : ∀ ω g, 1 ≤ g → (T ω = g ↔ (∀ j ∈ Finset.Ico 1 g, ω ∉ C j) ∧ ω ∈ C g))
    (hL : HasCondDistrib L (fun ω => (T ω : ℝ)) spanningLengthKernel P) :
    P.real {ω | T ω = 2} = 0 ∧ P.real {ω | T ω = 2} ≠ 1 / 2 := by
  rw [(ibdSharing_variableSize (N := fun j => if j = 1 then 1 else 2) (Na := 2) (G := 1)
    (fun j _ => by split_ifs <;> norm_num) (fun g hg => by simp [show g ≠ 1 by omega]) hC hind
    hCp hT hL).1 2 (by norm_num)]
  norm_num [Finset.prod_Ico_succ_top]

end DomainsTest.Biology.PopulationGenetics.Coalescent.IBDVariableSize
