/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.DerivedSet
public import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-! # The intrinsic Lebesgue number property of Atsuji metric spaces -/

public noncomputable section

open Set Metric Filter Topology Function

namespace Atsuji

variable {X : Type*} [MetricSpace X]

/-- **The intrinsic Lebesgue number property.**

A metric space has the Lebesgue number property when every cover by open subsets of the space
admits a positive radius such that each ball of that radius is contained in a cover member.
The radius may depend on the cover. The balls use the metric of the space itself.

Source: M. Atsuji,
[*Uniform continuity of continuous functions of metric spaces*](https://msp.org/pjm/1958/8-1/pjm-v8-n1-p02-s.pdf#page=3),
Pacific J. Math. 8 (1958), Theorem 1, p. 12, clause (7), characterizes the spaces using uniform
continuity of every continuous real-valued function (real-valued convention, p. 11). The
open-cover formulation is equivalent, derived here.
O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§17, Problem 17.23, p. 96, poses only the compact metric cover case. -/
@[expose]
def Lebesgue (X : Type*) [MetricSpace X] : Prop :=
  ∀ C : Set (Set X), (∀ U ∈ C, IsOpen U) → univ ⊆ ⋃₀ C →
    ∃ δ > 0, ∀ x : X, ∃ U ∈ C, ball x δ ⊆ U

private abbrev Separated (X : Type*) [MetricSpace X] :=
  ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B →
    ∃ δ > 0, ∀ a ∈ A, ∀ b ∈ B, δ ≤ dist a b

private abbrev Paired (X : Type*) [MetricSpace X] :=
  ∀ a b : ℕ → X, (∀ n, a n ≠ b n) → Tendsto (fun n ↦ dist (a n) (b n)) atTop (𝓝 0) →
    ∃ x : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 x) ∧
      Tendsto (b ∘ φ) atTop (𝓝 x)

private abbrev Core (X : Type*) [MetricSpace X] :=
  let D := derivedSet (univ : Set X)
  IsCompact D ∧ ∀ ε > 0, ∃ δ > 0, ∀ x ∉ thickening ε D, ∀ y : X, y ≠ x → δ ≤ dist x y

private lemma cover_to_uniform (h : Lebesgue X) {Y : Type*} [PseudoMetricSpace Y]
    {f : X → Y} (hf : Continuous f) : UniformContinuous f := by
  rw [Metric.uniformContinuous_iff]
  intro ε he
  let U (y : Y) := f ⁻¹' ball y (ε/2)
  obtain ⟨δ, hd, hδ⟩ := h (range U) (by rintro _ ⟨y, rfl⟩; exact isOpen_ball.preimage hf)
    (fun x _ ↦ mem_sUnion_of_mem (mem_ball_self (half_pos he) : f x ∈ ball (f x) (ε/2))
      (mem_range_self (f := U) (f x)))
  refine ⟨δ, hd, fun {x y} hxy ↦ ?_⟩
  obtain ⟨_, ⟨z, rfl⟩, hs⟩ := hδ x
  have hx : dist (f x) z < ε/2 := hs (mem_ball_self hd)
  have hy : dist (f y) z < ε/2 := hs (mem_ball.mpr (dist_comm x y ▸ hxy))
  linarith [dist_triangle_right (f x) (f y) z]

private lemma real_to_sep (h : ∀ f : C(X, ℝ), UniformContinuous f) : Separated X := by
  intro A B ha hb hab
  obtain ⟨f, hA, hB, _⟩ := exists_continuous_zero_one_of_isClosed ha hb hab
  obtain ⟨δ, hd, hδ⟩ := Metric.uniformContinuous_iff.mp (h f) 1 zero_lt_one
  refine ⟨δ, hd, fun a h₁ b h₂ ↦ le_of_not_gt fun hn ↦ ?_⟩
  have hh := hδ hn
  rw [hA h₁, hB h₂] at hh
  norm_num at hh

private lemma sep_to_pair (h : Separated X) : Paired X := by
  classical
  intro a b hne hd
  by_contra! no
  have na (x : X) (φ : ℕ → ℕ) (hφ : StrictMono φ) : ¬ Tendsto (a ∘ φ) atTop (𝓝 x) :=
    fun ha ↦ no x φ hφ ha (ha.congr_dist (hd.comp hφ.tendsto_atTop))
  have nb (x : X) (φ : ℕ → ℕ) (hφ : StrictMono φ) : ¬ Tendsto (b ∘ φ) atTop (𝓝 x) :=
    fun hb ↦ na x φ hφ ((tendsto_iff_of_dist (hd.comp hφ.tendsto_atTop)).2 hb)
  have avoid {u : ℕ → X} (hu : ∀ (x : X) (φ : ℕ → ℕ), StrictMono φ → ¬ Tendsto (u ∘ φ) atTop (𝓝 x))
      (x : X) : ∀ᶠ n in atTop, u n ≠ x := by
    by_contra! hh
    obtain ⟨φ, hφ, hk⟩ := extraction_of_frequently_atTop hh
    exact hu x φ hφ (tendsto_const_nhds.congr fun n ↦ (hk n).symm)
  obtain ⟨φ, _, hφ⟩ := exists_seq_of_forall_finset_exists (fun _ : ℕ ↦ True)
    (fun i j ↦ i < j ∧ a i ≠ b j ∧ a j ≠ b i) (by
      intro s _
      have H (i : ℕ) : ∀ᶠ j in atTop, i < j ∧ a i ≠ b j ∧ a j ≠ b i := by
        filter_upwards [eventually_gt_atTop i, avoid nb (a i), avoid na (b i)] with j hj hb ha
        exact ⟨hj, Ne.symm hb, ha⟩
      obtain ⟨j, hj⟩ := ((eventually_all_finset s).mpr fun i _ ↦ H i).exists
      exact ⟨j, trivial, hj⟩)
  have mono : StrictMono φ := fun i j hij ↦ (hφ i j hij).1
  have dis : Disjoint (range (a ∘ φ)) (range (b ∘ φ)) := by
    apply disjoint_left.mpr; rintro _ ⟨i, rfl⟩ ⟨j, he⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hφ i j hij).2.1 he.symm
    · exact hne _ he.symm
    · exact (hφ j i hji).2.2 he.symm
  obtain ⟨δ, hp, hh⟩ := h (range (a ∘ φ)) (range (b ∘ φ))
    (isClosed_range_of_not_tendsto fun x ψ hψ ↦ na x (φ ∘ ψ) (mono.comp hψ))
    (isClosed_range_of_not_tendsto fun x ψ hψ ↦ nb x (φ ∘ ψ) (mono.comp hψ)) dis
  obtain ⟨i, hi⟩ := ((hd.comp mono.tendsto_atTop).eventually (eventually_lt_nhds hp)).exists
  exact hi.not_ge (hh _ (mem_range_self i) _ (mem_range_self i))

private abbrev radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
private lemma radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity
private lemma radius_lim : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

private lemma pair_to_core (h : Paired X) : Core X := by
  let D := derivedSet (univ : Set X)
  constructor
  · apply IsSeqCompact.isCompact
    intro a ha
    have H (n : ℕ) := (accPt_iff_nhds.mp (mem_derivedSet.mp (ha n)))
      (ball (a n) (radius n)) (ball_mem_nhds _ (radius_pos n))
    choose b hb hn using H
    have hd : Tendsto (fun n ↦ dist (a n) (b n)) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (dist_comm _ _).trans_le (hb n).1.le) radius_lim
    obtain ⟨x, φ, hφ, hx, _⟩ := h a b (fun n ↦ Ne.symm (hn n)) hd
    exact ⟨x, (isClosed_derivedSet _).mem_of_tendsto hx (Eventually.of_forall fun n ↦ ha _),
      φ, hφ, hx⟩
  · intro ε he; by_contra! bad
    choose a ha b hn hd using fun n ↦ bad (radius n) (radius_pos n)
    have ht := squeeze_zero (fun n ↦ dist_nonneg (x := a n) (y := b n))
      (fun n ↦ (hd n).le) radius_lim
    obtain ⟨x, φ, hφ, hx, hy⟩ := h a b (fun n ↦ Ne.symm (hn n)) ht
    have hD : x ∈ D := by
      apply accPt_iff_nhds.mpr
      intro U hU
      obtain ⟨n, ha', hb'⟩ := ((hx.eventually hU).and (hy.eventually hU)).exists
      by_cases eq : a (φ n) = x
      · exact ⟨b (φ n), ⟨hb', trivial⟩, fun heq ↦ hn _ (heq.trans eq.symm)⟩
      · exact ⟨a (φ n), ⟨ha', trivial⟩, eq⟩
    obtain ⟨n, hball⟩ := (hx.eventually (ball_mem_nhds x he)).exists
    exact ha _ (mem_thickening_iff.mpr ⟨x, hD, hball⟩)

private lemma cover_of_kernel {K : Set X} (hK : IsCompact K)
    (hs : ∀ ε > 0, ∃ δ > 0, ∀ x ∉ thickening ε K, ∀ y : X, y ≠ x → δ ≤ dist x y) :
    Lebesgue X := by
  intro C ho hc
  obtain ⟨r, hr, hh⟩ := lebesgue_number_lemma_of_metric_sUnion hK ho (fun x _ ↦ hc (mem_univ x))
  obtain ⟨d, hd, hsep⟩ := hs (r/2) (half_pos hr)
  refine ⟨min (r/2) d, lt_min (half_pos hr) hd, fun x ↦ ?_⟩
  by_cases hx : x ∈ thickening (r/2) K
  · obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.mp hx
    obtain ⟨U, hu, hin⟩ := hh z hz
    refine ⟨U, hu, fun y hy ↦ hin (mem_ball.mpr ?_)⟩
    have hyx := (mem_ball.mp hy).trans_le (min_le_left _ _)
    linarith [dist_triangle y x z]
  · obtain ⟨U, hu, hU⟩ := mem_sUnion.mp (hc (mem_univ x))
    refine ⟨U, hu, fun y hy ↦ ?_⟩
    have he : y = x := by
      by_contra hn
      exact (hsep x hx y hn).not_gt ((dist_comm _ _).trans_lt ((mem_ball.mp hy).trans_le
        (min_le_right _ _)))
    exact he.symm ▸ hU

private lemma core_to_cover (h : Core X) : Lebesgue X := cover_of_kernel h.1 h.2

/-- **Atsuji's compact kernel criterion.**

In a metric space $X$ let $D$ be the set of nonisolated points. Every open cover of $X$ has a
positive Lebesgue number if and only if $D$ is compact and, for each $\varepsilon>0$, there is
$\delta>0$ such that every point outside the union of the $\varepsilon$-balls centered in $D$
is at distance at least $\delta$ from every other point of $X$. If $D$ is empty this requires
uniform isolation on all of $X$.

Source: M. Atsuji,
[*Uniform continuity of continuous functions of metric spaces*](https://msp.org/pjm/1958/8-1/pjm-v8-n1-p02-s.pdf#page=3),
Pacific J. Math. 8 (1958), Theorem 1, p. 12, clause (3), gives compactness of the accumulation
set and a sequential lower bound on isolation radii. The fixed-thickening and open-cover
formulations are equivalent, derived here.
O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§17, Problem 17.23, p. 96, poses only the compact metric cover case. -/
theorem compact_kernel_iff : Lebesgue X ↔
    IsCompact (derivedSet (univ : Set X)) ∧ ∀ ε > 0, ∃ δ > 0,
      ∀ x ∉ thickening ε (derivedSet (univ : Set X)), ∀ y : X, y ≠ x → δ ≤ dist x y :=
  ⟨fun h ↦ pair_to_core (sep_to_pair (real_to_sep fun f ↦ cover_to_uniform h f.continuous)),
    core_to_cover⟩

/-- **A compact set controlling the intrinsic Lebesgue numbers.**

Every open cover of a metric space $X$ has a positive Lebesgue number exactly when some compact
subset $K$ has the following property. For every $r>0$, points outside the union of the
$r$-balls about $K$ have a common positive lower bound for their distances to any distinct
point of $X$. The compact set may be empty.

Source: M. Atsuji,
[*Uniform continuity of continuous functions of metric spaces*](https://msp.org/pjm/1958/8-1/pjm-v8-n1-p02-s.pdf#page=3),
Pacific J. Math. 8 (1958), Theorem 1, p. 12, clause (3), uses the compact accumulation set and
a sequential lower bound on isolation radii. The arbitrary compact controlling set and the
open-cover formulation are equivalent, derived here.
O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§17, Problem 17.23, p. 96, poses only the compact metric cover case. -/
theorem exists_kernel_iff : Lebesgue X ↔ ∃ K : Set X, IsCompact K ∧ ∀ ε > 0, ∃ δ > 0,
    ∀ x ∉ thickening ε K, ∀ y : X, y ≠ x → δ ≤ dist x y :=
  ⟨fun h ↦ ⟨_, compact_kernel_iff.mp h⟩, fun ⟨_, hk, hs⟩ ↦ cover_of_kernel hk hs⟩

/-- **Real-valued tests for a uniform Lebesgue radius.**

Every open cover of a metric space $X$ has a positive Lebesgue number if and only if every
continuous real-valued function on $X$ is uniformly continuous.

Source: M. Atsuji,
[*Uniform continuity of continuous functions of metric spaces*](https://msp.org/pjm/1958/8-1/pjm-v8-n1-p02-s.pdf#page=3),
Pacific J. Math. 8 (1958), Theorem 1, p. 12, clause (7), states the function condition, with
the real-valued convention on p. 11. The open-cover formulation is equivalent, derived here.
O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§17, Problem 17.23, p. 96, poses only the compact metric cover case. -/
theorem real_tests_iff : Lebesgue X ↔ ∀ f : C(X, ℝ), UniformContinuous f :=
  ⟨fun h f ↦ cover_to_uniform h f.continuous,
    fun h ↦ core_to_cover (pair_to_core (sep_to_pair (real_to_sep h)))⟩

/-- **Uniform separation of disjoint closed sets in Atsuji spaces.**

Every open cover of a metric space $X$ has a positive Lebesgue number if and only if for every
pair of disjoint closed sets $A,B\subseteq X$ there is a positive lower bound for the distance
from any point of $A$ to any point of $B$. Either set is allowed to be empty.

Source: M. Atsuji,
[*Uniform continuity of continuous functions of metric spaces*](https://msp.org/pjm/1958/8-1/pjm-v8-n1-p02-s.pdf#page=3),
Pacific J. Math. 8 (1958), Theorem 1, p. 12, clause (4), separates neighborhoods of sets with
disjoint closures. The distance bound for disjoint closed sets and the open-cover formulation
are equivalent, derived here.
O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§17, Problem 17.23, p. 96, poses only the compact metric cover case. -/
theorem closed_sets_iff : Lebesgue X ↔ ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B →
    ∃ δ > 0, ∀ a ∈ A, ∀ b ∈ B, δ ≤ dist a b :=
  ⟨fun h ↦ real_to_sep (real_tests_iff.mp h), fun h ↦ core_to_cover (pair_to_core (sep_to_pair h))⟩

/-- **Paired sequences detect the Lebesgue number property.**

Every open cover of a metric space $X$ has a positive Lebesgue number exactly when the
following holds: for any two sequences $a_n,b_n$ in $X$ with $a_n\ne b_n$ for every $n$ and
$d(a_n,b_n)\to0$, there is a single strictly increasing subsequence of indices on which both
sequences converge to the same point of $X$.

Source: M. Atsuji,
[*Uniform continuity of continuous functions of metric spaces*](https://msp.org/pjm/1958/8-1/pjm-v8-n1-p02-s.pdf#page=3),
Pacific J. Math. 8 (1958), Theorem 1, p. 12, clauses (3) and (7), uses a sequential isolation
condition at the compact accumulation set and uniform continuity of continuous real functions.
The paired-subsequence and open-cover formulations are equivalent, derived here.
O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§17, Problem 17.23, p. 96, poses only the compact metric cover case. -/
theorem paired_sequences_iff : Lebesgue X ↔ ∀ a b : ℕ → X, (∀ n, a n ≠ b n) →
    Tendsto (fun n ↦ dist (a n) (b n)) atTop (𝓝 0) → ∃ x : X, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 x) ∧ Tendsto (b ∘ φ) atTop (𝓝 x) :=
  ⟨fun h ↦ sep_to_pair (closed_sets_iff.mp h), fun h ↦ core_to_cover (pair_to_core h)⟩

end Atsuji
