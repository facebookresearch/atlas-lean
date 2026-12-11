/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Hahn
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic

/-!
# Hahn decompositions modulo total variation

The disagreement between two Hahn cuts has not merely zero signed mass: every measurable
subset of it has zero signed mass. Conversely, changing a measurable cut on a set of zero
variation leaves its positive and negative restrictions unchanged.
-/

public section

open Set Filter MeasureTheory VectorMeasure

namespace MeasureTheory.SignedMeasure

variable {X : Type*} [MeasurableSpace X] {ν : SignedMeasure X}

/-- **The overlap of a positive and a negative set has zero total variation.**
Let $P,N$ be measurable sets for a real signed measure $\nu$. Suppose every measurable
subset of $P$ has nonnegative signed mass, and every measurable subset of $N$ has nonpositive
signed mass. Then $|\nu|(P\cap N)=0$, where $|\nu|$ is total variation.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9B, 9.23, p. 267,
and Exercise 1, p. 278, https://measure.axler.net/; the local overlap statement without
complementarity is derived here. -/
theorem variation_inter_eq_zero_of_positive_negative {P N : Set X}
    (hP : MeasurableSet P) (hN : MeasurableSet N) (hp : 0 ≤[P] ν) (hn : ν ≤[N] 0) :
    ν.variation (P ∩ N) = 0 := by
  refine (variation_apply_eq_zero (hP.inter hN)).2 fun t ht htm ↦ ?_
  have hpos := (restrict_le_restrict_iff 0 ν hP).mp hp htm (ht.trans inter_subset_left)
  have hneg := (restrict_le_restrict_iff ν 0 hN).mp hn htm (ht.trans inter_subset_right)
  exact le_antisymm hneg hpos

/-- **All four one-sided differences between two Hahn decompositions are variation-null.**
Suppose $(P,N)$ and $(Q,R)$ are two Hahn decompositions of a real signed measure $\nu$ on
$X$. Each pair is a measurable partition of $X$ into a positive set and a negative set:
every measurable subset of the first has nonnegative signed mass, and every measurable subset
of the second has nonpositive signed mass. The four sets $P\setminus Q$, $Q\setminus P$,
$N\setminus R$, and $R\setminus N$ each have total variation zero.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9B, Exercise 1,
p. 278, referring to 9.23, p. 267, https://measure.axler.net/. -/
theorem hahn_four_differences_variation_zero {P N Q R : Set X}
    (hP : MeasurableSet P) (hN : MeasurableSet N) (hp : 0 ≤[P] ν) (hn : ν ≤[N] 0)
    (hPN : IsCompl P N) (hQ : MeasurableSet Q) (hR : MeasurableSet R)
    (hq : 0 ≤[Q] ν) (hr : ν ≤[R] 0) (hQR : IsCompl Q R) :
    ν.variation (P \ Q) = 0 ∧ ν.variation (Q \ P) = 0 ∧
      ν.variation (N \ R) = 0 ∧ ν.variation (R \ N) = 0 := by
  obtain rfl := hPN.compl_eq
  obtain rfl := hQR.compl_eq
  have h₁ := variation_inter_eq_zero_of_positive_negative hP hR hp hr
  have h₂ := variation_inter_eq_zero_of_positive_negative hQ hN hq hn
  rw [compl_sdiff_compl, compl_sdiff_compl]
  exact ⟨h₁, h₂, h₂, h₁⟩

private theorem restrict_eq_of_ae_eq_variation {P Q : Set X} (hP : MeasurableSet P)
    (hQ : MeasurableSet Q) (h : P =ᵐ[ν.variation] Q) : ν.restrict P = ν.restrict Q := by
  have hnull {S : Set X} (hs : MeasurableSet S) (hz : ν.variation S = 0) : ν.restrict S = 0 := by
    apply variation_eq_zero.mp
    rw [variation_restrict hs, Measure.restrict_eq_zero.mpr hz]
  obtain ⟨h₁, h₂⟩ := ae_eq_set.mp h
  calc
    ν.restrict P = ν.restrict (P ∩ Q) := by
      simpa only [hnull (hP.diff hQ) h₁, add_zero] using (ν.restrict_inter_add_sdiff hP hQ).symm
    _ = ν.restrict Q := by
      rw [inter_comm]
      simpa only [hnull (hQ.diff hP) h₂, add_zero] using ν.restrict_inter_add_sdiff hQ hP

/-- **The measurable positive sides of Hahn decompositions form one almost-everywhere class.**
Fix a real signed measure $\nu$ and a measurable $P$ such that $\nu$ is nonnegative on
measurable subsets of $P$ and nonpositive on measurable subsets of $P^c$. For a measurable
$Q$, the same two sign conditions hold on $Q,Q^c$ if and only if $P$ and $Q$ agree outside
a set of $|\nu|$-measure zero.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9B, paragraph before
9.23, p. 267, and Exercise 1, p. 278, https://measure.axler.net/; the equivalence combines
the null-change observation with almost uniqueness. -/
theorem hahn_cut_iff_ae_eq_variation {P Q : Set X} (hP : MeasurableSet P) (hQ : MeasurableSet Q)
    (hp : 0 ≤[P] ν) (hn : ν ≤[Pᶜ] 0) : (0 ≤[Q] ν ∧ ν ≤[Qᶜ] 0) ↔ P =ᵐ[ν.variation] Q := by
  constructor
  · rintro ⟨hq, hr⟩
    obtain ⟨h₁, h₂, _⟩ := hahn_four_differences_variation_zero hP hP.compl hp hn isCompl_compl
      hQ hQ.compl hq hr isCompl_compl
    exact ae_eq_set.mpr ⟨h₁, h₂⟩
  · intro h
    have he := restrict_eq_of_ae_eq_variation hP hQ h
    have hc := restrict_eq_of_ae_eq_variation hP.compl hQ.compl (ae_eq_set_compl_compl.mpr h)
    simp only [restrict_zero] at hp hn ⊢
    exact ⟨he ▸ hp, hc ▸ hn⟩

end MeasureTheory.SignedMeasure
