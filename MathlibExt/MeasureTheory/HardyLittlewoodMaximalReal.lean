/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Hardy–Littlewood maximal function on the real line

Following S. Axler, *Measure, Integration & Real Analysis* (Graduate Texts in Mathematics 282,
Springer, 2020), §4A:

* `exists_subset_pairwiseDisjoint_ball_subset_ball_three_mul`: the finite Vitali covering lemma
  with constant 3, for balls in a pseudometric space;
* `exists_pairwiseDisjoint_Ioo_subset_iUnion_Ioo`: its case of bounded open intervals of ℝ
  (Axler, result 4.4);
* `hlMaximal`: the Hardy–Littlewood maximal function (Axler, definition 4.6);
* `isOpen_setOf_lt_hlMaximal`: its strict superlevel sets are open;
* `mul_volume_setOf_lt_hlMaximal_le` and `volume_setOf_lt_hlMaximal_le`: the Hardy–Littlewood
  maximal inequality with constant 3 (Axler, result 4.8).

Mathlib's `Vitali.exists_disjoint_subfamily_covering_enlargement_ball` applies to possibly infinite
families of open balls with uniformly bounded radii, for every enlargement factor greater than 3.
For a finite family of balls with positive radii, the factor 3 itself suffices.
-/

@[expose] public section

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

namespace MathlibExt.MeasureTheory.HardyLittlewoodMaximalReal

/-- **Finite Vitali covering lemma for balls, with constant $3$.** Let $X$ be a pseudometric
space, let $s$ be a finite index set, and for each $i \in s$ let $B(x_i, r_i)$ be the open ball
of center $x_i \in X$ and radius $r_i > 0$. Then there is a subset $u \subseteq s$ such that the
balls $B(x_j, r_j)$, $j \in u$, are pairwise disjoint and every ball $B(x_i, r_i)$, $i \in s$, is
contained in $B(x_j, 3 r_j)$ for some $j \in u$.

Derived here; S. Axler, *Measure, Integration & Real Analysis*, GTM 282, Springer, 2020, result
4.4 (§4A, p. 103), states the case of bounded nonempty open intervals of $\mathbb{R}$, with the
conclusion that the union of all the intervals is contained in the union of the tripled chosen
ones; the proof is Axler's greedy choice of a largest remaining ball. -/
theorem exists_subset_pairwiseDisjoint_ball_subset_ball_three_mul {α ι : Type*}
    [PseudoMetricSpace α] (s : Finset ι) (x : ι → α) (r : ι → ℝ) (hr : ∀ i ∈ s, 0 < r i) :
    ∃ u ⊆ s, (u : Set ι).PairwiseDisjoint (fun i => ball (x i) (r i)) ∧
      ∀ i ∈ s, ∃ j ∈ u, ball (x i) (r i) ⊆ ball (x j) (3 * r j) := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, subset_refl _, by simp, by simp⟩
  obtain ⟨j, hjs, hjmax⟩ := s.exists_max_image r hne
  set s' := s.filter (fun i => Disjoint (ball (x i) (r i)) (ball (x j) (r j))) with hs'
  have hj' : j ∉ s' := by
    simp only [hs', Finset.mem_filter, not_and]
    intro _ h
    have hj0 := hr j hjs
    exact Set.disjoint_left.1 h (mem_ball_self hj0) (mem_ball_self hj0)
  have hss : s' ⊂ s :=
    Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun h => hj' (h ▸ hjs)⟩
  obtain ⟨u', hu's, hu'd, hu'c⟩ :=
    ih s' hss (fun i hi => hr i (Finset.filter_subset _ _ hi))
  refine ⟨insert j u', ?_, ?_, ?_⟩
  · exact Finset.insert_subset hjs (hu's.trans (Finset.filter_subset _ _))
  · rw [Finset.coe_insert]
    exact hu'd.insert fun k hk _ => ((Finset.mem_filter.1 (hu's hk)).2).symm
  · intro i hi
    by_cases hd : Disjoint (ball (x i) (r i)) (ball (x j) (r j))
    · obtain ⟨k, hk, hsub⟩ := hu'c i (Finset.mem_filter.2 ⟨hi, hd⟩)
      exact ⟨k, Finset.mem_insert_of_mem hk, hsub⟩
    · refine ⟨j, Finset.mem_insert_self _ _, ?_⟩
      have hdist : dist (x i) (x j) < r i + r j :=
        dist_lt_add_of_nonempty_ball_inter_ball (Set.not_disjoint_iff_nonempty_inter.1 hd)
      apply ball_subset_ball'
      have := hjmax i hi
      linarith

/-- **Vitali covering lemma for finitely many intervals.** Let $n \in \mathbb{N}$ and let
$I_k = (a_k, b_k)$, $k = 1, \ldots, n$, be bounded open intervals of $\mathbb{R}$ with
$a_k < b_k$. Tripling gives $3 * I_k = (2a_k - b_k, 2b_k - a_k)$, preserving the midpoint.
There is a set $u$ of indices such that the intervals $I_k$, $k \in u$, are pairwise disjoint and

$$I_1 \cup \cdots \cup I_n \subseteq \bigcup_{k \in u} 3 * I_k.$$

S. Axler, *Measure, Integration & Real Analysis*, GTM 282, Springer, 2020, result 4.4 (§4A,
p. 103), with $3 * I$ as in Axler's definition 4.2 (p. 103). -/
theorem exists_pairwiseDisjoint_Ioo_subset_iUnion_Ioo {n : ℕ} (a b : Fin n → ℝ)
    (hab : ∀ i, a i < b i) :
    ∃ u : Finset (Fin n), (u : Set (Fin n)).PairwiseDisjoint (fun i => Ioo (a i) (b i)) ∧
      ⋃ i, Ioo (a i) (b i) ⊆ ⋃ k ∈ u, Ioo (2 * a k - b k) (2 * b k - a k) := by
  obtain ⟨u, -, hud, huc⟩ := exists_subset_pairwiseDisjoint_ball_subset_ball_three_mul
    Finset.univ (fun i => (a i + b i) / 2) (fun i => (b i - a i) / 2)
    (fun i _ => by linarith [hab i])
  have hI : ∀ i, Ioo (a i) (b i) = ball ((a i + b i) / 2) ((b i - a i) / 2) :=
    fun i => Real.Ioo_eq_ball _ _
  have h3 : ∀ i, Ioo (2 * a i - b i) (2 * b i - a i) =
      ball ((a i + b i) / 2) (3 * ((b i - a i) / 2)) := by
    intro i
    rw [Real.ball_eq_Ioo]
    congr 1 <;> ring
  refine ⟨u, by simpa only [hI] using hud, ?_⟩
  intro y hy
  obtain ⟨i, hi⟩ := mem_iUnion.1 hy
  obtain ⟨k, hk, hsub⟩ := huc i (Finset.mem_univ i)
  rw [hI] at hi
  exact mem_biUnion hk ((h3 k).symm ▸ hsub hi)

/-- **Hardy–Littlewood maximal function.** For $h : \mathbb{R} \to \mathbb{R}$, the
Hardy–Littlewood maximal function $h^* : \mathbb{R} \to [0, \infty]$ is

$$h^*(b) = \sup_{t > 0} \frac{1}{2t} \int_{b-t}^{b+t} |h|.$$

Here the integral is taken over the open interval $(b-t,b+t)$. Axler's Definition 4.6
(§4A, p. 104) treats Lebesgue measurable $h$; the extension to arbitrary $h$ via the lower
integral is derived here.

S. Axler, *Measure, Integration & Real Analysis*, GTM 282, Springer, 2020. -/
noncomputable def hlMaximal (h : ℝ → ℝ) (b : ℝ) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 < t), ENNReal.ofReal (2 * t)⁻¹ * ∫⁻ y in Ioo (b - t) (b + t), ‖h y‖ₑ

private theorem lt_hlMaximal_iff {h : ℝ → ℝ} {b : ℝ} {c : ℝ≥0∞} :
    c < hlMaximal h b ↔
      ∃ t, 0 < t ∧ c < ENNReal.ofReal (2 * t)⁻¹ * ∫⁻ y in Ioo (b - t) (b + t), ‖h y‖ₑ := by
  simp only [hlMaximal, lt_iSup_iff, exists_prop]

/-- **The strict superlevel sets of the Hardy–Littlewood maximal function are open.** For every
function $h : \mathbb{R} \to \mathbb{R}$ and every $c \in [0, \infty]$, the set
$\{b \in \mathbb{R} : h^*(b) > c\}$ is open, where $h^*$ is the Hardy–Littlewood maximal function
$h^*(b) = \sup_{t > 0} \frac{1}{2t} \int_{b-t}^{b+t} |h|$.
In the formula for $h^*(b)$, the integral is the lower Lebesgue integral over $(b-t,b+t)$.

The form for arbitrary $h$ and $c \in [0,\infty]$ is derived here. The remark after Example 4.7
(§4A, p. 104) of S. Axler, *Measure, Integration & Real Analysis*, GTM 282, Springer, 2020,
concerns Lebesgue measurable $h$ and real $c$; this is the result asked in Exercise 9
(§4A, p. 106). Negative real thresholds, for which the superlevel set is all of $\mathbb R$,
are not parameters here; the threshold $c=\infty$ is new. -/
theorem isOpen_setOf_lt_hlMaximal (h : ℝ → ℝ) (c : ℝ≥0∞) : IsOpen {b | c < hlMaximal h b} := by
  rw [isOpen_iff_mem_nhds]
  intro b hb
  obtain ⟨t, ht, hct⟩ := lt_hlMaximal_iff.1 hb
  set L := ∫⁻ y in Ioo (b - t) (b + t), ‖h y‖ₑ
  have hcont : Tendsto (fun s : ℝ => ENNReal.ofReal (2 * s)⁻¹ * L) (𝓝 t)
      (𝓝 (ENNReal.ofReal (2 * t)⁻¹ * L)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inl ?_)
    · exact ENNReal.tendsto_ofReal
        ((tendsto_const_nhds.mul tendsto_id).inv₀ (by positivity))
    · simp [ht]
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (lt_mem_nhds hct))
  have hδ : c < ENNReal.ofReal (2 * (t + ε / 2))⁻¹ * L := by
    refine hεs ?_
    rw [Real.dist_eq, show t + ε / 2 - t = ε / 2 by ring, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  filter_upwards [ball_mem_nhds b (half_pos hε)] with b' hb'
  rw [mem_ball, Real.dist_eq, abs_lt] at hb'
  refine lt_hlMaximal_iff.2 ⟨t + ε / 2, by positivity, hδ.trans_le ?_⟩
  gcongr ENNReal.ofReal _ * ?_
  refine lintegral_mono_set fun y hy => ⟨?_, ?_⟩
  · linarith [hy.1]
  · linarith [hy.2]

/-- **Hardy–Littlewood maximal inequality, for every function.** For every function
$h : \mathbb{R} \to \mathbb{R}$ and every $c \in [0, \infty]$,

$$c \cdot \lvert \{b \in \mathbb{R} : h^*(b) > c\} \rvert \le 3 \int_{\mathbb{R}} |h|,$$

where $\lvert \cdot \rvert$ is Lebesgue measure, $h^*$ is the Hardy–Littlewood maximal function
$h^*(b) = \sup_{t > 0} \frac{1}{2t} \int_{b-t}^{b+t} |h|$, both sides are computed in
$[0, \infty]$ with $0 \cdot \infty = 0$, and $\int_{\mathbb{R}} |h|$ is the (lower) Lebesgue
integral, possibly $\infty$.
In the formula for $h^*(b)$, the integral is the lower Lebesgue integral over $(b-t,b+t)$.

Derived here; S. Axler, *Measure, Integration & Real Analysis*, GTM 282, Springer, 2020, result
4.8 (§4A, p. 105), states the bound
$\lvert \{h^* > c\} \rvert \le \frac{3}{c} \lVert h \rVert_1$ for $h \in L^1(\mathbb{R})$ and real
$c > 0$; the proof is Axler's, through compact subsets, the Heine–Borel theorem and the Vitali
covering lemma. -/
theorem mul_volume_setOf_lt_hlMaximal_le (h : ℝ → ℝ) (c : ℝ≥0∞) :
    c * volume {b | c < hlMaximal h b} ≤ 3 * ∫⁻ y, ‖h y‖ₑ := by
  set U := {b | c < hlMaximal h b}
  have key : ∀ K ⊆ U, IsCompact K → c * volume K ≤ 3 * ∫⁻ y, ‖h y‖ₑ := by
    intro K hKU hK
    have hchoice : ∀ b ∈ K, ∃ t, 0 < t ∧
        c < ENNReal.ofReal (2 * t)⁻¹ * ∫⁻ y in ball b t, ‖h y‖ₑ := by
      intro b hb
      obtain ⟨t, ht, h'⟩ := lt_hlMaximal_iff.1 (hKU hb)
      exact ⟨t, ht, by rwa [Real.ball_eq_Ioo]⟩
    choose! T hT0 hTc using hchoice
    obtain ⟨s, hsK, hcover⟩ :=
      hK.elim_nhds_subcover (fun b => ball b (T b)) (fun b hb => ball_mem_nhds b (hT0 b hb))
    obtain ⟨u, hus, hud, huc⟩ :=
      exists_subset_pairwiseDisjoint_ball_subset_ball_three_mul s id T
        (fun i hi => hT0 i (hsK i hi))
    have hterm : ∀ j ∈ u, c * ENNReal.ofReal (2 * T j) ≤ ∫⁻ y in ball j (T j), ‖h y‖ₑ := by
      intro j hj
      have hpos : 0 < T j := hT0 j (hsK j (hus hj))
      calc c * ENNReal.ofReal (2 * T j)
          ≤ (ENNReal.ofReal (2 * T j)⁻¹ * ∫⁻ y in ball j (T j), ‖h y‖ₑ) *
              ENNReal.ofReal (2 * T j) := by
            gcongr
            exact (hTc j (hsK j (hus hj))).le
        _ = ∫⁻ y in ball j (T j), ‖h y‖ₑ := by
            rw [mul_comm (ENNReal.ofReal _), mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, mul_one]
    have hKsub : K ⊆ ⋃ j ∈ u, ball j (3 * T j) := by
      intro y hy
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (hcover hy)
      obtain ⟨j, hj, hsub⟩ := huc i hi
      exact mem_biUnion hj (hsub hyi)
    calc c * volume K ≤ c * ∑ j ∈ u, volume (ball j (3 * T j)) := by
          gcongr
          exact (measure_mono hKsub).trans (measure_biUnion_finset_le _ _)
      _ = 3 * ∑ j ∈ u, c * ENNReal.ofReal (2 * T j) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Real.volume_ball, show 2 * (3 * T j) = 3 * (2 * T j) by ring,
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          ring
      _ ≤ 3 * ∑ j ∈ u, ∫⁻ y in ball j (T j), ‖h y‖ₑ := by
          gcongr with j hj
          exact hterm j hj
      _ = 3 * ∫⁻ y in ⋃ j ∈ u, ball j (T j), ‖h y‖ₑ := by
          rw [lintegral_biUnion_finset (t := fun j => ball j (T j)) hud
            (fun j _ => measurableSet_ball)]
      _ ≤ 3 * ∫⁻ y, ‖h y‖ₑ :=
          mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le
  rw [(isOpen_setOf_lt_hlMaximal h c).measure_eq_iSup_isCompact, ENNReal.mul_iSup]
  refine iSup_le fun K => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hKU => ?_
  rw [ENNReal.mul_iSup]
  exact iSup_le fun hK => key K hKU hK

/-- **Hardy–Littlewood maximal inequality.** Let $h \in L^1(\mathbb{R})$, that is, $h$ is
integrable for Lebesgue measure, and let $c > 0$ be a real number. Then

$$\lvert \{b \in \mathbb{R} : h^*(b) > c\} \rvert \le \frac{3}{c} \lVert h \rVert_1,$$

where $\lvert \cdot \rvert$ is Lebesgue measure, $\lVert h \rVert_1 = \int_{\mathbb{R}} |h|$ and
$h^*$ is the Hardy–Littlewood maximal function
$h^*(b) = \sup_{t > 0} \frac{1}{2t} \int_{b-t}^{b+t} |h|$, with values in $[0, \infty]$.

S. Axler, *Measure, Integration & Real Analysis*, GTM 282, Springer, 2020, result 4.8 (§4A,
p. 105). -/
theorem volume_setOf_lt_hlMaximal_le {h : ℝ → ℝ} (hh : Integrable h) {c : ℝ} (hc : 0 < c) :
    volume {b | ENNReal.ofReal c < hlMaximal h b} ≤ ENNReal.ofReal (3 / c * ∫ y, |h y|) := by
  have hmain := mul_volume_setOf_lt_hlMaximal_le h (ENNReal.ofReal c)
  have hL : ∫⁻ y, ‖h y‖ₑ = ENNReal.ofReal (∫ y, |h y|) := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hh]
    rfl
  have hc0 : ENNReal.ofReal c ≠ 0 := by simp [hc]
  have hrw : ENNReal.ofReal (3 / c * ∫ y, |h y|) =
      3 * (∫⁻ y, ‖h y‖ₑ) / ENNReal.ofReal c := by
    rw [hL, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_div_of_pos hc]
    congr 1
    ring
  rw [hrw, ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hmain

end MathlibExt.MeasureTheory.HardyLittlewoodMaximalReal
