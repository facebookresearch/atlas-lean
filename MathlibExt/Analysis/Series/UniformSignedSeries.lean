/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-!
# Sign changes in uniformly convergent series of real functions

If absolute tails fail the uniform Cauchy criterion, one fixed sequence of signs detects this
failure on infinitely many disjoint blocks. On each block the signs align the summands at
one witness point, which is allowed to vary between blocks.
-/

public section

open Filter Finset Set
open scoped Topology

namespace MathlibExt.UniformSignedSeries

variable {X : Type*}

private abbrev prefixSum (f : ℕ → X → ℝ) := fun (N : ℕ) (x : X) ↦ ∑ n ∈ range N, f n x

private lemma limit_iff (f : ℕ → X → ℝ) :
    (∃ L, TendstoUniformly (prefixSum f) L atTop) ↔
      UniformCauchySeqOn (prefixSum f) atTop univ := by
  constructor
  · rintro ⟨L, h⟩; exact (tendstoUniformlyOn_univ.mpr h).uniformCauchySeqOn
  · intro h
    choose L hL using fun x : X ↦ cauchySeq_tendsto_of_complete (h.cauchySeq (mem_univ x))
    exact ⟨L, tendstoUniformlyOn_univ.mp (h.tendstoUniformlyOn_of_tendsto fun x _ ↦ hL x)⟩

private lemma block_iff (f : ℕ → X → ℝ) :
    (∃ L, TendstoUniformly (prefixSum f) L atTop) ↔
      ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ p, ∀ x, |∑ n ∈ Finset.Ico p q, f n x| < ε := by
  rw [limit_iff, Metric.uniformCauchySeqOn_iff]
  constructor
  · intro h ε hε; obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun p hp q hq x ↦ ?_⟩
    simpa [sum_Ico_eq_sub _ hq, Real.dist_eq, prefixSum] using
      hN q (hp.trans hq) p hp x (mem_univ x)
  · intro h ε hε; obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun p hp q hq x _ ↦ ?_⟩
    rcases le_total p q with pq | qp
    · rw [dist_comm]; simpa [Real.dist_eq, sum_Ico_eq_sub _ pq, prefixSum] using hN p hp q pq x
    · simpa [Real.dist_eq, sum_Ico_eq_sub _ qp, prefixSum] using hN q hq p qp x

private lemma dominated {f g : ℕ → X → ℝ} (hg : ∀ n x, |g n x| ≤ |f n x|)
    (hf : ∃ L, TendstoUniformly (prefixSum (fun n x ↦ |f n x|)) L atTop) :
    ∃ L, TendstoUniformly (prefixSum g) L atTop := by
  rw [block_iff] at hf ⊢
  intro ε hε; obtain ⟨N, hN⟩ := hf ε hε
  refine ⟨N, fun p hp q hq x ↦ ?_⟩
  exact (abs_sum_le_sum_abs ..).trans_lt <| (sum_le_sum (fun i _ ↦ hg i x)).trans_lt <|
    le_abs_self _ |>.trans_lt (hN p hp q hq x)

/-- **A divergent absolute tail admits one obstructing sign choice with any prescribed prefix.**
If the absolute partial sums of real functions $f_n$ on $X$ have no uniform limit, there is
$\varepsilon>0$ with the following property. Any prescribed finite initial sign pattern extends
to signs for which arbitrarily late finite blocks have signed sum at least $\varepsilon$ at
some point of $X$. The prefix and the lower cutoff for the block can be chosen independently.

Source: proved here. -/
theorem exists_bad_sign_extension (f : ℕ → X → ℝ)
    (h : ¬ ∃ L, TendstoUniformly (fun N x ↦ ∑ n ∈ range N, |f n x|) L atTop) :
    ∃ ε > (0 : ℝ), ∀ (K : ℕ) (v : ℕ → Bool), ∃ u : ℕ → Bool,
      (∀ n < K, u n = v n) ∧ ∀ N : ℕ, ∃ p ≥ N, ∃ q > p, ∃ x,
        ε ≤ ∑ n ∈ Finset.Ico p q, (if u n then f n x else -f n x) := by
  classical
  change ¬ ∃ L, TendstoUniformly (prefixSum (fun n x ↦ |f n x|)) L atTop at h
  rw [block_iff] at h; push Not at h
  obtain ⟨ε, he, bad⟩ := h
  choose p hp q hq x hx using bad
  have pos (N : ℕ) : p N < q N := by
    by_contra! hh
    have z := hx N; simp [Finset.Ico_eq_empty_of_le hh] at z; linarith
  refine ⟨ε, he, fun K v ↦ ?_⟩
  let T : ℕ → ℕ := Nat.rec K (fun _ t ↦ q t)
  have step (i : ℕ) : T (i+1) = q (T i) := rfl
  have inc : StrictMono T := strictMono_nat_of_lt_succ fun i ↦ (hp (T i)).trans_lt (pos _)
  let U : ℕ → Bool := fun n ↦ if n < K then v n else
    decide (∃ i, n ∈ Finset.Ico (p (T i)) (q (T i)) ∧ 0 ≤ f n (x (T i)))
  refine ⟨U, fun n hn ↦ by simp [U, hn], fun N ↦ ?_⟩
  let B := T N
  refine ⟨p B, (inc.id_le N).trans (hp B), q B, pos B, x B, ?_⟩
  have align (n : ℕ) (hn : n ∈ Finset.Ico (p B) (q B)) :
      (if U n then f n (x B) else -f n (x B)) = |f n (x B)| := by
    have lo := (Finset.mem_Ico.mp hn).1
    have hi := (Finset.mem_Ico.mp hn).2
    have nk : ¬ n < K := not_lt.mpr <| (inc.monotone (Nat.zero_le N)).trans ((hp B).trans lo)
    have uniq (j : ℕ) (hj : n ∈ Finset.Ico (p (T j)) (q (T j))) : j = N := by
      obtain ⟨jl, ju⟩ := Finset.mem_Ico.mp hj
      rcases lt_trichotomy j N with lt | eq | gt
      · have := inc.monotone (Nat.succ_le_of_lt lt); rw [step] at this
        exact False.elim ((ju.trans_le (this.trans ((hp B).trans lo))).false)
      · exact eq
      · have := inc.monotone (Nat.succ_le_of_lt gt); rw [step] at this
        exact False.elim ((hi.trans_le (this.trans ((hp _).trans jl))).false)
    by_cases hsign : 0 ≤ f n (x B)
    · have ok : ∃ j, n ∈ Finset.Ico (p (T j)) (q (T j)) ∧ 0 ≤ f n (x (T j)) := ⟨N, hn, hsign⟩
      have hu : U n = true := by dsimp only [U]; rw [ite_eq_right nk, decide_eq_true ok]
      simp [hu, abs_of_nonneg hsign]
    · have no : ¬ ∃ j, n ∈ Finset.Ico (p (T j)) (q (T j)) ∧ 0 ≤ f n (x (T j)) := by
        rintro ⟨j, hj, hj'⟩; rw [uniq j hj] at hj'; exact hsign hj'
      have hu : U n = false := by dsimp only [U]; rw [ite_eq_right nk, decide_eq_false no]
      simp [hu, abs_of_neg (lt_of_not_ge hsign)]
  rw [sum_congr rfl align]
  simpa only [abs_of_nonneg (sum_nonneg fun n _ ↦ abs_nonneg (f n (x B)))] using hx B

/-- **Uniform convergence of every signed series characterizes uniform absolute convergence.**
For real functions $f_n$ on a set $X$, the ordinary partial sums of $|f_n|$ have a uniform limit
exactly when the partial sums of $\sigma_n f_n$ have a uniform limit for every fixed sequence
of signs $\sigma_n\in\{-1,1\}$. Each sign sequence can have its own limit and convergence rate.

Source: proved here. -/
theorem absolute_iff_all_signs (f : ℕ → X → ℝ) :
    (∃ L, TendstoUniformly (fun N x ↦ ∑ n ∈ range N, |f n x|) L atTop) ↔
    ∀ u : ℕ → Bool, ∃ L, TendstoUniformly
      (fun N x ↦ ∑ n ∈ range N, if u n then f n x else -f n x) L atTop := by
  constructor
  · intro h u; apply dominated (f := f) _ h; intro n x; split <;> simp
  · intro allSigns; by_contra h
    obtain ⟨ε, he, extn⟩ := exists_bad_sign_extension f h
    obtain ⟨u, _, hu⟩ := extn 0 (fun _ ↦ true)
    obtain ⟨N, hN⟩ := (block_iff _).mp (allSigns u) ε he
    obtain ⟨p, hp, q, hq, x, hx⟩ := hu N
    exact (hN p hp q hq.le x).not_ge (hx.trans (le_abs_self _))

/-- **Uniform convergence of all subseries is equivalent to uniform absolute convergence.**
For real functions $f_n$ on $X$, all masked series have uniformly convergent partial sums if and
only if the partial sums of $|f_n|$ converge uniformly. A mask keeps or omits each term and is
independent of $x$. No common rate across the masks is assumed.

Source: proved here. -/
theorem absolute_iff_all_subseries (f : ℕ → X → ℝ) :
    (∃ L, TendstoUniformly (fun N x ↦ ∑ n ∈ range N, |f n x|) L atTop) ↔
    ∀ u : ℕ → Bool, ∃ L, TendstoUniformly
      (fun N x ↦ ∑ n ∈ range N, if u n then f n x else 0) L atTop := by
  constructor
  · intro h u; apply dominated (f := f) _ h; intro n x; split <;> simp [abs_nonneg]
  · intro h; apply (absolute_iff_all_signs f).mpr; intro u
    obtain ⟨L, hl⟩ := h u; obtain ⟨M, hm⟩ := h (fun n ↦ !(u n))
    refine ⟨L-M, ?_⟩
    apply tendstoUniformlyOn_univ.mp
    apply ((tendstoUniformlyOn_univ.mpr hl).sub (tendstoUniformlyOn_univ.mpr hm)).congr
    filter_upwards with N x _
    simp only [Pi.sub_apply, ← sum_sub_distrib]
    apply sum_congr rfl; intro n _; cases u n <;> simp

/-- **A nonmeagre set of convergent sign choices forces uniform absolute convergence.**
Give the sign sequences the product topology, with each sign discrete. For a series of real
functions, the signs giving uniformly convergent partial sums form a nonmeagre set if and only
if the partial sums of the absolute values converge uniformly.

Source: proved here. -/
theorem absolute_iff_nonmeagre_signs (f : ℕ → X → ℝ) :
    (∃ L, TendstoUniformly (fun N x ↦ ∑ n ∈ range N, |f n x|) L atTop) ↔
    ¬ IsMeagre {u : ℕ → Bool | ∃ L, TendstoUniformly
      (fun N x ↦ ∑ n ∈ range N, if u n then f n x else -f n x) L atTop} := by
  classical
  constructor
  · intro h
    apply not_isMeagre_of_mem_residual
    exact Filter.Eventually.of_forall ((absolute_iff_all_signs f).mp h)
  · intro good; by_contra h
    obtain ⟨ε, he, extn⟩ := exists_bad_sign_extension f h
    let D (N : ℕ) : Set (ℕ → Bool) := {u | ∃ p ≥ N, ∃ q > p, ∃ x,
      ε ≤ ∑ n ∈ Finset.Ico p q, (if u n then f n x else -f n x)}
    have isopen (N : ℕ) : IsOpen (D N) := by
      apply isOpen_iff_mem_nhds.mpr
      rintro u ⟨p, hp, q, hq, x, hx⟩
      have coords (i : ℕ) : ∀ᶠ v : ℕ → Bool in 𝓝 u, v i = u i := by
        have H := (continuous_apply (A := fun _ : ℕ ↦ Bool) i).tendsto u
        rw [nhds_discrete Bool] at H; exact tendsto_pure.mp H
      filter_upwards [((Finset.Ico p q).eventually_all).mpr (fun i _ ↦ coords i)] with v hv
      refine ⟨p, hp, q, hq, x, ?_⟩
      exact hx.trans_eq (sum_congr rfl fun i hi ↦ by rw [hv i hi])
    have dense (N : ℕ) : Dense (D N) := by
      intro v
      choose u hu hb using fun K ↦ extn K v
      apply mem_closure_of_tendsto (f := u) (b := atTop) _ (.of_forall fun K ↦ hb K N)
      apply tendsto_pi_nhds.mpr; intro i; apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop i] with K hK using (hu K i hK).symm
    have generic : ∀ᶠ u in residual (ℕ → Bool), ∀ N, u ∈ D N :=
      eventually_countable_forall.mpr fun N ↦ residual_of_dense_open (isopen N) (dense N)
    apply good
    filter_upwards [generic] with u hu
    rintro ⟨L, hl⟩
    obtain ⟨N, hN⟩ := (block_iff _).mp ⟨L, hl⟩ ε he
    obtain ⟨p, hp, q, hq, x, hx⟩ := hu N
    exact (hN p hp q hq.le x).not_ge (hx.trans (le_abs_self _))

end MathlibExt.UniformSignedSeries
