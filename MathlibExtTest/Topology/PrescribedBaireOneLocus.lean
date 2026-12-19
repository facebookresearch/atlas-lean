/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.PrescribedBaireOneLocus
import MathlibExt.Topology.BaireOnePopcornDirichlet
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Separation.GDelta

open Set Filter MathlibExt.BaireLoci
open scoped Topology

-- A decreasing continuous approximation on ℝ can vanish in the limit at exactly the irrationals.
example : ∃ (f : ℝ → ℝ) (u : ℕ → ℝ → ℝ), Antitone u ∧ (∀ n, Continuous (u n)) ∧
    (∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (f x))) ∧ 0 < f 0 ∧ ∀ x, f x = 0 ↔ Irrational x := by
  obtain ⟨f, u, _, hc, hm, hb, hlim, hz⟩ :=
    (isGdelta_iff_zeroSet_decreasing_limit _).mp IsGδ.setOfPred_irrational
  have h₀ : 0 ≤ f 0 := ge_of_tendsto (hlim 0) (.of_forall fun n ↦ (hb n 0).1)
  refine ⟨f, u, hm, hc, hlim, lt_of_le_of_ne h₀ (fun h ↦ ?_), hz⟩
  have hi : Irrational 0 := (hz 0).mp h.symm
  simp at hi

-- The reverse zero-set criterion gives a countable closed cover of the nonzero locus.
example {X : Type*} [MetricSpace X] {f : X → ℝ} {u : ℕ → X → ℝ} (hf : UpperSemicontinuous f)
    (hu : ∀ n, Continuous (u n)) (hm : Antitone u) (hb : ∀ n x, u n x ∈ Icc 0 1)
    (hlim : ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (f x))) :
    ∃ C : ℕ → Set X, (∀ n, IsClosed (C n)) ∧ {x | f x ≠ 0} = ⋃ n, C n := by
  have hg := (isGdelta_iff_zeroSet_decreasing_limit {x | f x = 0}).mpr
    ⟨f, u, hf, hu, hm, hb, hlim, fun _ ↦ Iff.rfl⟩
  obtain ⟨O, ho, hO⟩ := hg.eq_iInter_nat
  refine ⟨fun n ↦ (O n)ᶜ, fun n ↦ (ho n).isClosed_compl, ?_⟩
  change {x | f x = 0}ᶜ = ⋃ n, (O n)ᶜ
  rw [hO, compl_iInter]

-- Every countable subset of ℝ, not just the rationals, is an exact discontinuity set.
example {E : Set ℝ} (hE : E.Countable) :
    ∃ f : ℝ → ℝ, IsBaireOne f ∧ ∀ x, ¬ContinuousAt f x ↔ x ∈ E := by
  obtain ⟨f, hf, h⟩ := (dense_isGdelta_iff_baireOne_continuitySet Eᶜ).mp
    ⟨hE.dense_compl ℝ, hE.isGδ_compl⟩
  exact ⟨f, hf, fun x ↦ by simp [h x]⟩

-- Jiří Lebl, *Basic Analysis I*, v6.3, §6.2, Exercise 6.2.16, p. 244: the popcorn function
-- is a pointwise limit of continuous functions. Use that existing theorem, then test its locus.
example (f : ℝ → ℝ) (hq : ∀ q : ℚ, 0 ≤ q → q ≤ 1 → f q = 1 / q.den)
    (hi : ∀ x ∈ Icc (0 : ℝ) 1, Irrational x → f x = 0) :
    let g := fun x : Icc (0 : ℝ) 1 ↦ f x
    IsBaireOne g ∧ Dense {x | ContinuousAt g x} ∧ IsGδ {x | ContinuousAt g x} := by
  let g := fun x : Icc (0 : ℝ) 1 ↦ f x
  have hg : IsBaireOne g := Real.isBaireOne_popcorn_Icc f hq hi
  exact ⟨hg, (dense_isGdelta_iff_baireOne_continuitySet {x | ContinuousAt g x}).mpr
    ⟨g, hg, fun _ ↦ Iff.rfl⟩⟩
