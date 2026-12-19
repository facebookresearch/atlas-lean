/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.AbsoluteConvergenceLocus
import MathlibExt.Topology.BaireOneContinuityPoints
import Mathlib.Topology.Separation.GDelta
import Mathlib.Analysis.PSeries

open Set Filter Finset MathlibExt.AbsoluteConvergenceLocus
open scoped Topology

private noncomputable def harmonicCap (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)

private lemma cap_nonneg (n : ℕ) : 0 ≤ harmonicCap n := by unfold harmonicCap; positivity

private lemma cap_anti : Antitone harmonicCap := by
  intro i j hij
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast (show i+1 ≤ j+1 by omega)

private lemma cap_null : Tendsto harmonicCap atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

private lemma cap_div : ¬ Summable harmonicCap := by
  intro h; apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ)) 1).mp
  exact h.congr fun n ↦ by simp [harmonicCap]

-- The harmonic envelope permits precisely the rationals as the absolute convergence locus,
-- while the ordinary partial sums of the same continuous functions tend uniformly to zero.
example : ∃ f : ℕ → ℝ → ℝ, (∀ n, Continuous (f n)) ∧ (∀ n x, |f n x| ≤ harmonicCap n) ∧
    TendstoUniformly (fun N x ↦ ∑ n ∈ range N, f n x) 0 atTop ∧
    Set.range ((↑) : ℚ → ℝ) = {x | Summable (fun n ↦ |f n x|)} :=
  (uniform_zero_locus_iff _ _ cap_nonneg cap_anti cap_null).mpr
    ⟨(countable_range _).isGδ_compl, fun h ↦ (cap_div h).elim⟩

-- A summable geometric envelope cannot have even a single exceptional point.
example : ¬ ∃ f : ℕ → ℝ → ℝ, (∀ n, Continuous (f n)) ∧ (∀ n x, |f n x| ≤ (1/2 : ℝ)^n) ∧
    TendstoUniformly (fun N x ↦ ∑ n ∈ range N, f n x) 0 atTop ∧
    ({0} : Set ℝ) = {x | Summable (fun n ↦ |f n x|)} := by
  intro h
  have anti : Antitone (fun n : ℕ ↦ (1/2 : ℝ)^n) := by
    apply antitone_nat_of_succ_le; intro n; rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)
  have H := (uniform_zero_locus_iff ({0} : Set ℝ) (fun n ↦ (1/2 : ℝ)^n) (fun n ↦ by positivity)
    anti (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))).mp h
  have impossible : (1 : ℝ) ∈ ({0} : Set ℝ) := by rw [H.2 summable_geometric_two]; trivial
  norm_num at impossible

-- The full space is possible even under a cap identically zero.
example : ∃ f : ℕ → ℝ → ℝ, (∀ n, Continuous (f n)) ∧ (∀ n x, |f n x| ≤ 0) ∧
    TendstoUniformly (fun N x ↦ ∑ n ∈ range N, f n x) 0 atTop ∧
    univ = {x | Summable (fun n ↦ |f n x|)} :=
  (uniform_zero_locus_iff univ (fun _ ↦ 0) (by simp) (fun _ _ _ ↦ le_rfl) tendsto_const_nhds).mpr
    ⟨by simp, fun _ ↦ rfl⟩

-- An everywhere-divergent absolute series can have continuous terms and uniformly null signed
-- partial sums under the harmonic envelope.
example : ∃ f : ℕ → ℝ → ℝ, (∀ n, Continuous (f n)) ∧ (∀ n x, |f n x| ≤ harmonicCap n) ∧
    TendstoUniformly (fun N x ↦ ∑ n ∈ range N, f n x) 0 atTop ∧
    ∀ x, ¬ Summable (fun n ↦ |f n x|) := by
  obtain ⟨f, hc, hb, hu, eq⟩ := (uniform_zero_locus_iff (∅ : Set ℝ) harmonicCap
    cap_nonneg cap_anti cap_null).mpr ⟨by simp, fun h ↦ (cap_div h).elim⟩
  exact ⟨f,hc,hb,hu,fun x h ↦ (show x ∈ (∅ : Set ℝ) from eq.symm ▸ h).elim⟩

-- Infinite total variation of a sequence of continuous functions is a Gδ condition on the point.
example {X : Type*} [TopologicalSpace X] (v : ℕ → X → ℝ) (hv : ∀ n, Continuous (v n)) :
    IsGδ {x | ¬ Summable (fun n ↦ |v (n+1) x - v n x|)} :=
  isGδ_compl_locus (fun n x ↦ v (n+1) x - v n x) (fun n ↦ (hv (n+1)).sub (hv n))

-- A cap may vanish at every even index and still realize convergence exactly on a closed interval.
example : ∃ u : ℕ → ℝ → ℝ, (∀ n, Continuous (u n)) ∧ (∀ n x, u (2*n) x = 0) ∧
    ∀ x, Summable (fun n ↦ u n x) ↔ x ∈ Icc (0 : ℝ) 1 := by
  let a (n : ℕ) : ℝ := if n % 2 = 0 then 0 else 1
  have div : ¬ Summable a := by
    intro h
    have inj : Function.Injective (fun n : ℕ ↦ 2*n+1) := by intro i j e; dsimp at e; omega
    have odd (n : ℕ) : a (2*n+1) = 1 := by simp [a]
    have H := (h.comp_injective inj).tendsto_atTop_zero
    change Tendsto (fun n : ℕ ↦ a (2*n+1)) atTop (𝓝 0) at H
    simp only [odd] at H
    have eq : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds H
    norm_num at eq
  obtain ⟨u,hc,hb,hs⟩ := realize_nonnegative (s := Icc (0 : ℝ) 1) isClosed_Icc.isOpen_compl.isGδ
    a (fun n ↦ by dsimp [a]; split <;> norm_num) div
  refine ⟨u,hc,fun n x ↦ ?_,hs⟩
  exact le_antisymm (by simpa [a] using (hb (2*n) x).2) (hb (2*n) x).1

-- Jiří Lebl, Basic Analysis I, v6.3, §6.2, Exercise 6.2.17, p. 245: recover the rational indicator
-- as an iterated pointwise limit. The inner approximations are continuous cutoffs of partial
-- sums of our nonnegative series, with values clipped to [0,1].
example : ∃ g : ℕ → ℝ → ℝ, (∀ k, IsBaireOne (g k)) ∧ ∀ x, Tendsto (fun k ↦ g k x) atTop
    (𝓝 ((Set.range ((↑) : ℚ → ℝ)).indicator (1 : ℝ → ℝ) x)) := by
  classical
  let Q := Set.range ((↑) : ℚ → ℝ)
  obtain ⟨u,hc,hb,hs⟩ := realize_nonnegative (s := Q) (countable_range _).isGδ_compl
    harmonicCap cap_nonneg cap_div
  let S := fun n x ↦ ∑ i ∈ range n, u i x
  let g := fun (k : ℕ) (x : ℝ) ↦ if x ∈ Q then max 0 (min 1 (k+1 - ∑' i, u i x)) else 0
  refine ⟨g, fun k ↦ ⟨fun n x ↦ max 0 (min 1 (k+1-S n x)), ?_, ?_⟩, ?_⟩
  · intro n; exact continuous_const.max (continuous_const.min
      (continuous_const.sub (continuous_finsetSum _ fun i _ ↦ hc i)))
  · intro x; by_cases hx : x ∈ Q
    · simp only [g, ite_eq_left hx]
      exact tendsto_const_nhds.max (tendsto_const_nhds.min
        (((hs x).mpr hx).tendsto_sum_tsum_nat.const_sub _))
    · have T := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i ↦ (hb i x).1)).mp
        (fun h ↦ hx ((hs x).mp h))
      simp only [g, ite_eq_right hx]; apply tendsto_const_nhds.congr'
      filter_upwards [T.eventually_ge_atTop ((k:ℝ)+1)] with n hn
      dsimp [S]; grind
  · intro x; by_cases hx : x ∈ Q
    · change Tendsto (fun k ↦ g k x) atTop (𝓝 (Q.indicator 1 x))
      rw [indicator_of_mem hx]; apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (∑' i, u i x)]
        with k hk
      simp [g,hx,min_eq_left (by linarith : 1 ≤ (k:ℝ)+1-∑' i, u i x)]
    · change Tendsto (fun k ↦ g k x) atTop (𝓝 (Q.indicator 1 x))
      simp [g,hx]
