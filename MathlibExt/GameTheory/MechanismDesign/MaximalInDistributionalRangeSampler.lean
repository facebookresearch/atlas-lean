/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.MaximalInDistributionalRange
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# A common-random-seed sampler for finite distributional menus

This file constructs a common-seed implementation of an MIDR rule on a finite menu, rather than
assuming a mechanism that realizes the rule. For the incentive guarantee, the sampled outcomes
must have the selected marginals and each bidder's Groves pivot must ignore its own report.

The menu is a finite family `μ : K → PMF A` of laws on a finite outcome set, and the
distributional range is `Set.range μ`. Before any report is read, the seed draws one outcome
for each menu entry, independently: the seed law `seedLaw μ` on `K → A` gives the seed `s`
probability `∏ k, μ k (s k)`. At the report profile `r`, the mechanism finds the menu entry
`k` whose law the MIDR rule `L` chooses, outputs that entry's sample `s k`, and charges Groves
payments. The `k`-th coordinate of the seed has law `μ k` (`seedLaw_map_eval`), so the sampled
outcome at `r` has law `L r`, and the bridge applies.

For a nonempty finite menu, an MIDR rule exists (`exists_isMaximalInDistributionalRange`).
The sampler `argmaxMechanism μ h` uses such a rule with realized Groves payments. For every pivot
`h` independent of the payer's own report, this sampler is truthful in expectation for
quasilinear utility. This is a mathematical construction, not an efficient sampling algorithm.

## Main results

* `seedLaw`, `seedLaw_apply`, `seedLaw_map_eval`: the independent product of the menu laws and
  its coordinate marginals.
* `realizedMechanism_law`, `expectedMechanism_law`: both samplers have the selected outcome law.
* `realizedMechanism_isTruthfulInExpectation`, `expectedMechanism_isTruthfulInExpectation`:
  for an MIDR rule and an own-report-independent pivot, either payment scheme is truthful in
  expectation for quasilinear agents.
* `exists_isMaximalInDistributionalRange`, `argmaxMechanism_isTruthfulInExpectation`: an MIDR rule
  exists on every finite nonempty menu; its argmax sampler has the same incentive guarantee when
  the realized Groves charges use an own-report-independent pivot.

## References

* S. Dughmi, "A truthful randomized mechanism for combinatorial public projects via convex
  optimization", *Proc. ACM EC* 2011, extended version arXiv:1103.0041, §2.2, for the MIDR rule
  and truthfulness in expectation. The independent-coordinate seed, the seeded payment rules,
  and the finite-menu argmax sampler are derived here.
-/

namespace MathlibExt.GameTheory.MechanismDesign.MaximalInDistributionalRange.CommonSeed

open Finset

section SeedLaw

variable {K A : Type*} [Fintype K] [DecidableEq K] [Fintype A]

omit [Fintype K] [DecidableEq K] in
/-- The masses of a law on a finite set sum to `1`. -/
private theorem sum_coe (μ : PMF A) : ∑ a, μ a = 1 := by
  have h := μ.tsum_coe
  rwa [tsum_fintype] at h

theorem sum_prod_eq_one (μ : K → PMF A) : ∑ s : K → A, ∏ k, μ k (s k) = 1 := by
  rw [← Fintype.prod_sum]
  simp [sum_coe]

/-- **The seed law.** One outcome for each menu entry `k`, drawn from `μ k`, independently. -/
noncomputable def seedLaw (μ : K → PMF A) : PMF (K → A) :=
  PMF.ofFintype (fun s ↦ ∏ k, μ k (s k)) (sum_prod_eq_one μ)

theorem seedLaw_apply (μ : K → PMF A) (s : K → A) : seedLaw μ s = ∏ k, μ k (s k) := rfl

/-- **Marginals.** The sample of menu entry `k` has law `μ k`. -/
theorem seedLaw_map_eval (μ : K → PMF A) (k : K) : (seedLaw μ).map (fun s ↦ s k) = μ k := by
  classical
  ext a
  rw [PMF.map_apply, tsum_fintype]
  simp only [seedLaw_apply]
  let f : ∀ _ : K, A → ENNReal := fun j b ↦ if j = k then (if b = a then μ j b else 0) else μ j b
  have h1 : ∀ s : K → A, (if a = s k then ∏ j, μ j (s j) else 0) = ∏ j, f j (s j) := by
    intro s
    by_cases hs : s k = a
    · rw [ite_eq_left hs.symm]
      refine prod_congr rfl fun j _ ↦ ?_
      by_cases hj : j = k
      · subst hj
        simp [f, hs]
      · simp [f, hj]
    · rw [ite_eq_right (Ne.symm hs)]
      symm
      exact prod_eq_zero (mem_univ k) (by simp [f, hs])
  rw [sum_congr rfl fun s _ ↦ h1 s, ← Fintype.prod_sum, prod_eq_single k]
  · simp [f]
  · intro j _ hj
    simp [f, hj, sum_coe]
  · intro hk
    exact absurd (mem_univ k) hk

end SeedLaw

section Mechanism

variable {ι K A : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K] [Fintype A]

omit [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K] [Fintype A] in
/-- **The chosen menu entry.** An index whose law is the one the rule `L` chooses at `r`. -/
noncomputable def choiceIndex (μ : K → PMF A) (L : (ι → A → ℝ) → Set.range μ)
    (r : ι → A → ℝ) : K :=
  (L r).2.choose

omit [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K] [Fintype A] in
theorem menu_choiceIndex (μ : K → PMF A) (L : (ι → A → ℝ) → Set.range μ) (r : ι → A → ℝ) :
    μ (choiceIndex μ L r) = L r :=
  (L r).2.choose_spec

/-- **Seeded rule with realized Groves payments.** Output the sample of the chosen entry and
charge each agent the Groves payment of that outcome. -/
noncomputable def realizedRule (μ : K → PMF A) (L : (ι → A → ℝ) → Set.range μ)
    (h : ι → (ι → A → ℝ) → ℝ) (s : K → A) (r : ι → A → ℝ) : A × (ι → ℝ) :=
  (s (choiceIndex μ L r), fun i ↦ h i r - VCG.othersWelfare r i (s (choiceIndex μ L r)))

/-- **The common-seed sampler with realized Groves payments.** -/
noncomputable def realizedMechanism (μ : K → PMF A) (L : (ι → A → ℝ) → Set.range μ)
    (h : ι → (ι → A → ℝ) → ℝ) : RandomizedMechanism (fun _ : ι ↦ A → ℝ) (A × (ι → ℝ)) :=
  (seedLaw μ).map (realizedRule μ L h)

/-- The sampler's outcome at `r` has the law that `L` chooses at `r`. -/
theorem realizedMechanism_law (μ : K → PMF A) (L : (ι → A → ℝ) → Set.range μ)
    (h : ι → (ι → A → ℝ) → ℝ) (r : ι → A → ℝ) :
    (realizedMechanism μ L h).map (fun g ↦ (g r).1) = L r := by
  rw [realizedMechanism, PMF.map_comp]
  change (seedLaw μ).map (fun s ↦ s (choiceIndex μ L r)) = _
  rw [seedLaw_map_eval, menu_choiceIndex μ L r]

/-- **The sampler is truthful in expectation.** For an MIDR rule on the menu and pivot terms
independent of the own report. -/
theorem realizedMechanism_isTruthfulInExpectation {μ : K → PMF A}
    {L : (ι → A → ℝ) → Set.range μ} (hL : IsMaximalInDistributionalRange (Set.range μ) L)
    {h : ι → (ι → A → ℝ) → ℝ} (hh : VCG.IndependentOfOwn h) :
    (realizedMechanism μ L h).IsTruthfulInExpectation (Taxation.quasilinearUtility (fun _ θ ↦ θ)) :=
  isTruthfulInExpectation_realizedGroves hL hh _ (realizedMechanism_law μ L h) (by
    intro g hg r i
    rw [realizedMechanism, PMF.support_map] at hg
    obtain ⟨s, -, rfl⟩ := hg
    rfl)

/-- **Seeded rule with expected Groves payments.** -/
noncomputable def expectedRule (μ : K → PMF A) (L : (ι → A → ℝ) → Set.range μ)
    (h : ι → (ι → A → ℝ) → ℝ) (s : K → A) (r : ι → A → ℝ) : A × (ι → ℝ) :=
  (s (choiceIndex μ L r), expectedGrovesPayment (fun u ↦ (L u : PMF A)) h r)

/-- **The common-seed sampler with expected Groves payments.** -/
noncomputable def expectedMechanism (μ : K → PMF A) (L : (ι → A → ℝ) → Set.range μ)
    (h : ι → (ι → A → ℝ) → ℝ) : RandomizedMechanism (fun _ : ι ↦ A → ℝ) (A × (ι → ℝ)) :=
  (seedLaw μ).map (expectedRule μ L h)

theorem expectedMechanism_law (μ : K → PMF A) (L : (ι → A → ℝ) → Set.range μ)
    (h : ι → (ι → A → ℝ) → ℝ) (r : ι → A → ℝ) :
    (expectedMechanism μ L h).map (fun g ↦ (g r).1) = L r := by
  rw [expectedMechanism, PMF.map_comp]
  change (seedLaw μ).map (fun s ↦ s (choiceIndex μ L r)) = _
  rw [seedLaw_map_eval, menu_choiceIndex μ L r]

/-- For an MIDR choice rule `L` and a pivot `h` that ignores each payer's own report, the sampler
charging the expected Groves payment at every realization is truthful in expectation for
quasilinear utility. -/
theorem expectedMechanism_isTruthfulInExpectation {μ : K → PMF A}
    {L : (ι → A → ℝ) → Set.range μ} (hL : IsMaximalInDistributionalRange (Set.range μ) L)
    {h : ι → (ι → A → ℝ) → ℝ} (hh : VCG.IndependentOfOwn h) :
    (expectedMechanism μ L h).IsTruthfulInExpectation (Taxation.quasilinearUtility (fun _ θ ↦ θ)) :=
  isTruthfulInExpectation_expectedGroves hL hh _ (expectedMechanism_law μ L h) (by
    intro g hg r
    rw [expectedMechanism, PMF.support_map] at hg
    obtain ⟨s, -, rfl⟩ := hg
    rfl)

omit [DecidableEq ι] [Fintype K] [DecidableEq K] in
/-- On a finite nonempty menu there exists a rule whose selected law maximizes expected reported
welfare over the menu at every report profile. -/
theorem exists_isMaximalInDistributionalRange [Finite K] [Nonempty K] (μ : K → PMF A) :
    ∃ L : (ι → A → ℝ) → Set.range μ, IsMaximalInDistributionalRange (Set.range μ) L := by
  have := Fintype.ofFinite K
  have hmax : ∀ v : ι → A → ℝ, ∃ k, ∀ j, expectedWelfare v (μ j) ≤ expectedWelfare v (μ k) := by
    intro v
    obtain ⟨k, -, hk⟩ :=
      exists_max_image univ (fun j ↦ expectedWelfare v (μ j)) univ_nonempty
    exact ⟨k, fun j ↦ hk j (mem_univ j)⟩
  choose c hc using hmax
  refine ⟨fun v ↦ ⟨μ (c v), c v, rfl⟩, ?_⟩
  rintro v ⟨_, j, rfl⟩
  exact hc v j

omit [DecidableEq ι] [Fintype K] [DecidableEq K] in
/-- **An argmax MIDR rule** for a finite nonempty menu (ties broken by choice). -/
noncomputable def argmaxRule [Finite K] [Nonempty K] (μ : K → PMF A) : (ι → A → ℝ) → Set.range μ :=
  (exists_isMaximalInDistributionalRange μ).choose

omit [DecidableEq ι] [Fintype K] [DecidableEq K] in
theorem argmaxRule_isMaximalInDistributionalRange [Finite K] [Nonempty K] (μ : K → PMF A) :
    IsMaximalInDistributionalRange (Set.range μ) (argmaxRule (ι := ι) μ) :=
  (exists_isMaximalInDistributionalRange μ).choose_spec

/-- **The argmax sampler** with realized Groves payments for a finite nonempty menu. -/
noncomputable def argmaxMechanism [Nonempty K] (μ : K → PMF A) (h : ι → (ι → A → ℝ) → ℝ) :
    RandomizedMechanism (fun _ : ι ↦ A → ℝ) (A × (ι → ℝ)) :=
  realizedMechanism μ (argmaxRule μ) h

/-- For a finite nonempty menu `μ`, `argmaxMechanism μ h` with realized Groves payments is
truthful in expectation for quasilinear agents if each bidder's pivot is independent of that
bidder's own report. -/
theorem argmaxMechanism_isTruthfulInExpectation [Nonempty K] (μ : K → PMF A)
    {h : ι → (ι → A → ℝ) → ℝ} (hh : VCG.IndependentOfOwn h) :
    (argmaxMechanism μ h).IsTruthfulInExpectation (Taxation.quasilinearUtility (fun _ θ ↦ θ)) :=
  realizedMechanism_isTruthfulInExpectation (argmaxRule_isMaximalInDistributionalRange μ) hh

end Mechanism

end MathlibExt.GameTheory.MechanismDesign.MaximalInDistributionalRange.CommonSeed
