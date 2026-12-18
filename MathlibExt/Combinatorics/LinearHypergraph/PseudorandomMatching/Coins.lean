/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Combinatorics.RandomSubset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Real

/-!
# The coins of one nibble round

One round of the nibble used for the sparsified pseudorandom matching result (Corollary 4.3 of
D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture*, Ann. of Math. 198 (2023), 537–618) flips independent coins: one per edge, with
probability `p`, and one equalising coin per vertex `u`, with probability
`1 - (1 - p) ^ (D - d(u))`. This file collects the probability facts about such coins that do
not depend on the hypergraph.

## Main results

* `randomSubsetLaw_real_containsEvent_inter_avoidEvent`: for disjoint `A` and `B`,
  `P(A ⊆ R, B ∩ R = ∅) = ∏_{a ∈ A} p a * ∏_{b ∈ B} (1 - p b)`.
* `exists_forall_notMem_of_sum_lt_one`: the union bound in existence form.
* `eqProb`, `one_sub_eqProb`, `eqProb_mem_Icc`: the equalising-coin probability.
* `survival_identity`: the product identity behind the uniform survival probability
  `(1 - p) ^ (1 + r (D - 1))` of every edge.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval Finset
open MathlibExt.Probability.Combinatorics.RandomSubset

namespace MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching

variable {α : Type*}

/-- **Probability of a coin pattern.** Let $\alpha$ be a finite set and $R \subseteq \alpha$ the
random subset that contains each $a \in \alpha$ independently with probability $p_a \in [0, 1]$. If
$A, B \subseteq \alpha$ are disjoint, then
$$\mathbb P(A \subseteq R,\ B \cap R = \emptyset) = \prod_{a \in A} p_a \prod_{b \in B} (1 - p_b).$$

This standard consequence of independence is derived here. -/
theorem randomSubsetLaw_real_containsEvent_inter_avoidEvent [Fintype α] (p : α → I)
    {A B : Finset α} (hAB : Disjoint A B) :
    (randomSubsetLaw p).real (containsEvent A ∩ avoidEvent B) =
      (∏ a ∈ A, (p a : ℝ)) * ∏ b ∈ B, (1 - (p b : ℝ)) := by
  classical
  have hev : containsEvent A ∩ avoidEvent B = Set.univ.pi (fun a =>
      if a ∈ A then ({true} : Set Bool) else if a ∈ B then ({false} : Set Bool) else Set.univ) := by
    ext ω
    simp only [containsEvent, avoidEvent, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi,
      Set.mem_univ, true_implies]
    constructor
    · rintro ⟨h1, h2⟩ a
      by_cases ha : a ∈ A
      · simp [ha, h1 a ha]
      · by_cases hb : a ∈ B
        · simp [ha, hb, h2 a hb]
        · simp [ha, hb]
    · intro h
      refine ⟨fun a ha => by simpa [ha] using h a, fun a hb => ?_⟩
      have ha : a ∉ A := fun ha => Finset.disjoint_left.1 hAB ha hb
      simpa [ha, hb] using h a
  have hfull : ∀ (s : Finset α) (g : α → ℝ), ∏ a ∈ s, g a = ∏ a, if a ∈ s then g a else 1 :=
    fun s g => by rw [prod_ite_mem, univ_inter]
  rw [hev, measureReal_def, randomSubsetLaw, Measure.pi_pi, ENNReal.toReal_prod, hfull A,
    hfull B, ← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  by_cases ha : a ∈ A
  · have hb : a ∉ B := Finset.disjoint_left.1 hAB ha
    simp only [ha, hb, ↓reduceIte, mul_one]
    exact bernoulliMeasure_real_apply_of_mem_of_notMem (p a) (measurableSet_singleton true)
      rfl (by simp)
  · by_cases hb : a ∈ B
    · simp only [ha, hb, ↓reduceIte, one_mul]
      exact bernoulliMeasure_real_apply_of_notMem_of_mem (p a) (measurableSet_singleton false)
        (by simp) rfl
    · simp [ha, hb]

/-- **Union bound, existence form.** Let $\mu$ be a probability measure on a measurable space
$\Omega$, let $s$ be a finite index set and let $B_i \subseteq \Omega$ for $i \in s$, where
$\mu(B_i)$ is the outer measure when $B_i$ is not measurable. If $\sum_{i \in s} \mu(B_i) < 1$, then
some $\omega \in \Omega$ lies in no $B_i$ with $i \in s$.

Derived here from the union bound. -/
theorem exists_forall_notMem_of_sum_lt_one {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Finset ι) (B : ι → Set Ω)
    (h : ∑ i ∈ s, μ.real (B i) < 1) : ∃ ω, ∀ i ∈ s, ω ∉ B i := by
  by_contra hne
  push Not at hne
  have hcov : (Set.univ : Set Ω) ⊆ ⋃ i ∈ s, B i := fun ω _ => by
    obtain ⟨i, hi, hω⟩ := hne ω
    exact Set.mem_biUnion hi hω
  have h1 : μ.real Set.univ ≤ μ.real (⋃ i ∈ s, B i) :=
    measureReal_mono hcov (measure_ne_top _ _)
  rw [probReal_univ] at h1
  linarith [measureReal_biUnion_finset_le (μ := μ) s B]

-- **Equalising-coin probability.** For an edge probability `p` and a degree deficit `x`, the
-- probability $1 - (1 - p)^x$ (real power) that a vertex with deficit `x` is removed by its
-- equalising coin.
noncomputable def eqProb (p x : ℝ) : ℝ :=
  1 - (1 - p) ^ x

theorem one_sub_eqProb (p x : ℝ) : 1 - eqProb p x = (1 - p) ^ x := by
  rw [eqProb, sub_sub_cancel]

-- The equalising-coin probability lies in $[0, 1]$ when $0 \le p \le 1$ and $x \ge 0$.
theorem eqProb_mem_Icc {p x : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx : 0 ≤ x) :
    eqProb p x ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ (1 - p) ^ x := Real.rpow_nonneg (by linarith) x
  have h1 : (1 - p) ^ x ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hx
  constructor <;> rw [eqProb] <;> linarith

/-- **Uniform survival identity.** For $0 \le p < 1$, real degrees $d_u$ and a real `D`,
$(1 - p) \prod_{u \in s} (1 - p)^{d_u - 1} \bigl(1 - \mathrm{eqProb}(p, D - d_u)\bigr)
= (1 - p)^{1 + |s| (D - 1)}$: an edge `e` with vertex set `s` avoids its own coin, the coins of
the other edges at its vertices and the equalising coins of its vertices with a probability that
does not depend on the degrees. -/
private theorem survival_identity {ι : Type*} (s : Finset ι) (d : ι → ℝ) {p : ℝ} (D : ℝ)
    (hp1 : p < 1) :
    (1 - p) * ∏ u ∈ s, ((1 - p) ^ (d u - 1) * (1 - eqProb p (D - d u))) =
      (1 - p) ^ (1 + (s.card : ℝ) * (D - 1)) := by
  have hpos : 0 < 1 - p := by linarith
  have hfac : ∀ u ∈ s, (1 - p) ^ (d u - 1) * (1 - eqProb p (D - d u)) = (1 - p) ^ (D - 1) :=
    fun u _ => by
      rw [one_sub_eqProb, ← Real.rpow_add hpos]
      congr 1
      ring
  rw [prod_congr rfl hfac, prod_const, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
    Real.rpow_add hpos, Real.rpow_one, mul_comm (D - 1)]

end MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching
