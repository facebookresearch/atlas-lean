/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.LeastSquaresDating
import Mathlib.Tactic.NormNum

/-!
# Tests for the weighted least-squares dating criterion

The trees have two tips: root `1`, tips `2` and `3` dated `0` and `1`, with `s = 1` and `c = 1`.

* With branch lengths `1` and `2` the weights are positive, the hypotheses of
  `wlsDatingCriterion_minimizer` hold, the rescaled criterion vanishes at `(1, -1)`, and so the
  only minimizer over `ω > 0` is `(ω, t₁) = (1, -1)`.
* With both branch lengths `2` the rescaled criterion vanishes at `(0, -2)`, so the criterion has
  no minimizer over `ω > 0`.
* With both tips dated `0` the rate is not identifiable.
* Two independent Gaussian coordinates on `ℝ × ℝ` satisfy the hypotheses of
  `hasLaw_relaxedClock`.
-/

public section

namespace DomainsTest.Biology.Phylogenetics.LeastSquaresDating

open Finset MeasureTheory ProbabilityTheory
open Domains.Biology.Phylogenetics.LeastSquaresDating

/-- The tip dates `0` at node `2` and `1` at node `3`. -/
private def tip (i : ℕ) : ℝ := if i = 2 then 0 else 1

private theorem hIcc : Icc 2 (2 * 2 - 1) = {2, 3} := by decide

private theorem hyps_ha : ∀ i ∈ Icc 2 (2 * 2 - 1), (fun _ : ℕ => 1) i ∈ Icc 1 (2 - 1) := by
  intro i _
  simp

private theorem hyps_hroot : ∀ i ∈ Icc 1 (2 - 1), ∃ k, (fun _ : ℕ => 1)^[k] i = 1 := by
  intro i hi
  refine ⟨0, ?_⟩
  simp only [mem_Icc] at hi
  simp only [Function.iterate_zero, id_eq]
  omega

private theorem hyps_htip : ∃ i ∈ Icc 2 (2 * 2 - 1), ∃ j ∈ Icc 2 (2 * 2 - 1), tip i ≠ tip j :=
  ⟨2, by decide, 3, by decide, by norm_num [tip]⟩

/-- The rescaled criterion of the two-tip tree with branch lengths `b`, at `(ω, β)`. -/
private theorem rescaled_two (b : ℕ → ℝ) (ω β : ℝ) :
    wlsDatingCriterion 2 1 1 (fun _ => 1) b (fun i => ω * tip i) 1 (fun _ => β) =
      ((b 2 + 1) / 1)⁻¹ * (b 2 - (0 - β)) ^ 2 + ((b 3 + 1) / 1)⁻¹ * (b 3 - (ω - β)) ^ 2 := by
  simp only [wlsDatingCriterion, hIcc]
  rw [sum_pair (by norm_num)]
  norm_num [tip]

/-- With branch lengths `1` and `2`, the two weights are positive. -/
example : ∀ i ∈ Icc 2 (2 * 2 - 1),
    0 < (((fun i : ℕ => if i = 2 then (1 : ℝ) else 2) i + 1 / (1 : ℕ)) / (1 : ℕ))⁻¹ :=
  wlsDatingCriterion_weight_pos one_pos one_pos fun i _ => by split_ifs <;> norm_num

/-- With branch lengths `1` and `2`, the only minimizer over `ω > 0` is `(1, -1)`. -/
example : ∀ q ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Fin 1 → ℝ)),
    IsMinOn (fun q : ℝ × (Fin (2 - 1) → ℝ) =>
        wlsDatingCriterion 2 1 1 (fun _ => 1) (fun i => if i = 2 then 1 else 2) tip q.1 q.2)
      (Set.Ioi 0 ×ˢ Set.univ) q ↔ q = (1, fun _ => -1) := by
  have h := wlsDatingCriterion_minimizer (n := 2) (s := 1) (c := 1) (a := fun _ => 1)
    (b := fun i => if i = 2 then 1 else 2) (tip := tip) le_rfl one_pos one_pos
    (fun i _ => by split_ifs <;> norm_num) hyps_ha hyps_hroot hyps_htip
  obtain ⟨-, -, -, -, htransfer⟩ := h
  have hmin : IsMinOn (fun p : ℝ × (Fin (2 - 1) → ℝ) => wlsDatingCriterion 2 1 1 (fun _ => 1)
      (fun i => if i = 2 then 1 else 2) (fun i => p.1 * tip i) 1 p.2) Set.univ
      ((1 : ℝ), fun _ => (-1 : ℝ)) := by
    refine isMinOn_univ_iff.2 fun p => ?_
    have h0 : wlsDatingCriterion 2 1 1 (fun _ => 1) (fun i => if i = 2 then 1 else 2)
        (fun i => (1 : ℝ) * tip i) 1 (fun _ => -1) = 0 := by
      rw [rescaled_two]
      norm_num
    simp only
    rw [h0]
    simp only [wlsDatingCriterion]
    refine sum_nonneg fun i _ => ?_
    split_ifs <;> positivity
  intro q hq
  rw [(htransfer _ hmin).2 one_pos q hq]
  simp

/-- With both branch lengths `2`, the criterion has no minimizer over `ω > 0`. -/
example : ¬∃ q ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Fin 1 → ℝ)),
    IsMinOn (fun q : ℝ × (Fin (2 - 1) → ℝ) =>
        wlsDatingCriterion 2 1 1 (fun _ => 1) (fun _ => 2) tip q.1 q.2)
      (Set.Ioi 0 ×ˢ Set.univ) q := by
  have h := wlsDatingCriterion_minimizer (n := 2) (s := 1) (c := 1) (a := fun _ => 1)
    (b := fun _ => 2) (tip := tip) le_rfl one_pos one_pos (fun _ _ => by norm_num) hyps_ha
    hyps_hroot hyps_htip
  obtain ⟨-, -, -, -, htransfer⟩ := h
  have hmin : IsMinOn (fun p : ℝ × (Fin (2 - 1) → ℝ) => wlsDatingCriterion 2 1 1 (fun _ => 1)
      (fun _ => 2) (fun i => p.1 * tip i) 1 p.2) Set.univ ((0 : ℝ), fun _ => (-2 : ℝ)) := by
    refine isMinOn_univ_iff.2 fun p => ?_
    have h0 : wlsDatingCriterion 2 1 1 (fun _ => 1) (fun _ => 2) (fun i => (0 : ℝ) * tip i) 1
        (fun _ => -2) = 0 := by
      rw [rescaled_two]
      norm_num
    simp only
    rw [h0]
    simp only [wlsDatingCriterion]
    exact sum_nonneg fun i _ => by positivity
  rw [(htransfer _ hmin).1]
  norm_num

/-- With both tips dated `0`, every value of the criterion is taken at the rate `2`. -/
example (ω : ℝ) (t : Fin (2 - 1) → ℝ) : ∃ t' : Fin (2 - 1) → ℝ,
    wlsDatingCriterion 2 1 1 (fun _ => 1) (fun _ => 2) (fun _ => 0) 2 t' =
      wlsDatingCriterion 2 1 1 (fun _ => 1) (fun _ => 2) (fun _ => 0) ω t :=
  (wlsDatingCriterion_not_identifiable (t₀ := 0) hyps_ha fun _ _ => rfl).1 ω t 2 two_ne_zero

/-- Two independent Gaussian coordinates satisfy the hypotheses of the relaxed-clock law. -/
example (ω ξ Δ : ℝ) (hω : 0 ≤ ω) (hΔ : 0 ≤ Δ) :
    HasLaw (fun x : ℝ × ℝ => x.1 * Δ + x.2)
      (gaussianReal (ω * Δ) (ξ ^ 2 * Δ ^ 2 + ω * Δ / (1 : ℕ)).toNNReal)
      ((gaussianReal ω (ξ ^ 2).toNNReal).prod (gaussianReal 0 (ω * Δ / (1 : ℕ)).toNNReal)) :=
  (hasLaw_relaxedClock hω hΔ one_pos measurePreserving_fst.hasLaw measurePreserving_snd.hasLaw
    (indepFun_prod (X := id) (Y := id) measurable_id measurable_id)).1

end DomainsTest.Biology.Phylogenetics.LeastSquaresDating
