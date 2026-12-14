/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FunctionalAnalysis.CesaroOperator
public import Mathlib.Topology.Order.LiminfLimsup
import MathlibExt.Analysis.Series.Kronecker
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.Linarith

/-!
# Arithmetic-mean limits under permutation

An injective selection with convergent means can be completed to a permutation by reserving
sufficiently late slots for missing terms. The alteration is absolutely summable after
division by the index plus one. For bounded data, feedback between terms below and above
a target produces a subsequence with that mean; the endpoints come from convergent subsequences.
-/

public section

open Filter Finset Set Topology
open MathlibExt.Analysis.FunctionalAnalysis.CesaroOperator

namespace Real

private lemma sublinear {y : ℕ → ℝ} {L : ℝ} (h : Tendsto (cesaroMean y) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ y n / ((n:ℝ) + 1)) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hr := (tendsto_natCast_div_add_atTop (1:ℝ)).comp (tendsto_add_atTop_nat 1)
  have H := ((tendsto_add_atTop_iff_nat 1).mpr h).sub (hr.mul h)
  rw [one_mul, sub_self] at H; apply H.congr; intro n
  change cesaroMean y (n+1) - ((n+1:ℕ):ℝ) / (((n+1:ℕ):ℝ)+1) * cesaroMean y n = _
  simp only [cesaroMean,Nat.cast_add_one, sum_range_succ]; field_simp; ring

private lemma mean_of_summable_div (z : ℕ → ℝ) (hz : Summable (fun n : ℕ ↦ z n / ((n:ℝ)+1))) :
    Tendsto (cesaroMean z) atTop (𝓝 0) := by
  let b (n : ℕ) := (n:ℝ)+1
  have h₁ : Monotone b := by intro i j hij; dsimp [b]; exact_mod_cast Nat.add_le_add_right hij 1
  have h₂ : Tendsto b atTop atTop := tendsto_atTop_mono (fun n ↦ by dsimp [b]; linarith)
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have H := MetaMathlibExt.tendsto_sum_range_mul_div_of_tendsto h₁ h₂ hz.hasSum.tendsto_sum_nat
  have h := H.add hz.tendsto_atTop_zero; rw [add_zero] at h
  apply h.congr; intro n
  have he (k : ℕ) : b k * (z k / ((k:ℝ)+1)) = z k := by dsimp [b]; field_simp
  simp only [he, cesaroMean, b, sum_range_succ, add_div]

/-- **Completing a Cesàro-convergent injective selection to a permutation.**
Let $x$ be a real sequence and $f$ an injective map of the nonnegative integers to themselves.
Suppose the arithmetic means of $x_{f(n)}$ tend to $L$. For any infinite set $S$ of positions,
there is a permutation $e$ that agrees with $f$ outside $S$ and has reordered mean limit $L$,
with $\sum_n |x_{e(n)}-x_{f(n)}|/(n+1)$ finite. Neither $x$ nor its selected terms
are assumed bounded.

Source: proved here. -/
theorem exists_perm_cesaro_of_injective (x : ℕ → ℝ) (f : ℕ → ℕ) (hf : Function.Injective f)
    (S : Set ℕ) (hS : S.Infinite) {L : ℝ} (h : Tendsto (cesaroMean (x ∘ f)) atTop (𝓝 L)) :
    ∃ e : Equiv.Perm ℕ, (∀ n ∉ S, e n = f n) ∧
      Summable (fun n : ℕ ↦ |x (e n)-x (f n)| / ((n:ℝ)+1)) ∧
      Tendsto (cesaroMean (x ∘ e)) atTop (𝓝 L) := by
  have small (k : ℕ) : ∀ᶠ n : ℕ in atTop, |x k - x (f n)| / ((n:ℝ)+1) ≤ (1/2:ℝ)^k := by
    have hc := (tendsto_const_div_atTop_nhds_zero_nat (x k)).comp (tendsto_add_atTop_nat 1)
    have ht := (hc.sub (sublinear h)).abs
    have h' := ht.eventually_lt_const (by norm_num : |(0:ℝ)-0| < (1/2:ℝ)^k)
    filter_upwards [h'] with n hn
    change |x k / ((n+1:ℕ):ℝ) - x (f n) / ((n:ℝ)+1)| < _ at hn
    rw [Nat.cast_add_one, ← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)] at hn
    exact hn.le
  have hfreq : ∃ᶠ n in atTop, n ∈ S := Nat.frequently_atTop_iff_infinite.mpr hS
  obtain ⟨g,hg,hg'⟩ := extraction_forall_of_frequently (fun k ↦ hfreq.and_eventually (small k))
  obtain ⟨e,he,hr⟩ := Function.Embedding.schroeder_bernstein_of_rel hf hg.injective
    (fun n j ↦ j = f n ∨ n = g j) (fun _ ↦ Or.inl rfl) (fun _ ↦ Or.inr rfl)
  let z (n : ℕ) := x (e n) - x (f n)
  let D (n : ℕ) := |z n| / ((n:ℝ)+1)
  have hd : Summable D := by
    apply (hg.injective.summable_iff (fun n hn ↦ ?_)).mp
    · apply (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).of_nonneg_of_le
      · intro k; dsimp [D]; positivity
      · intro k; rcases hr (g k) with hh | hh
        · simp [D,z,hh]
        · have H := hg.injective hh; simpa [D,z,← H] using (hg' k).2
    · have hh := (hr n).resolve_right (fun H ↦ hn ⟨e n,H.symm⟩); simp [D,z,hh]
  have hs : Summable (fun n : ℕ ↦ z n / ((n:ℝ)+1)) := by
    apply Summable.of_norm; have hab (n : ℕ) : |(n:ℝ)+1| = n+1 := abs_of_nonneg (by positivity)
    simpa only [D,norm_eq_abs,abs_div,hab] using hd
  refine ⟨Equiv.ofBijective e he,fun n hn ↦ (hr n).resolve_right (fun H ↦ hn (H ▸ (hg' _).1)),
    hd,?_⟩
  have H := h.add (mean_of_summable_div z hs); rw [add_zero] at H; apply H.congr; intro n
  change cesaroMean (x ∘ f) n + cesaroMean z n = cesaroMean (x ∘ e) n
  simp only [cesaroMean,Function.comp_apply,z,sum_sub_distrib]; ring

private lemma cesaro_of_tendsto {y : ℕ → ℝ} {L : ℝ} (hy : Tendsto y atTop (𝓝 L)) :
    Tendsto (cesaroMean y) atTop (𝓝 L) := by
  have H := (tendsto_add_atTop_iff_nat 1).mpr hy.cesaro
  change Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), y k) / ((n : ℝ) + 1)) atTop (𝓝 L)
  simpa only [Nat.cast_add_one, div_eq_inv_mul] using H

/-- **Selecting a subsequence whose centered partial sums stay uniformly bounded.**
Suppose the real sequence $x$ visits each of $[L-B,L]$ and $[L,L+B]$ arbitrarily late.
The remaining terms need not be bounded. One can select a strictly increasing sequence of
indices so that the sum of the first $n$ selected deviations from $L$ stays in $[-B,B]$
for every $n$, including $n=0$.

Source: proved here. -/
theorem exists_subseq_bounded_mean_discrepancy (x : ℕ → ℝ) (L B : ℝ)
    (hl : ∃ᶠ k in atTop, x k ∈ Set.Icc (L - B) L) (hu : ∃ᶠ k in atTop, x k ∈ Set.Icc L (L + B)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ n, |∑ k ∈ Finset.range n, (x (f k)-L)| ≤ B := by
  choose lo hlo hxl using frequently_atTop.mp hl
  choose up hup hxu using frequently_atTop.mp hu
  let pick (p : ℕ × ℝ) := if p.2 < 0 then up (p.1+1) else lo (p.1+1)
  let step (p : ℕ × ℝ) : ℕ × ℝ := (pick p,p.2 + (x (pick p)-L))
  let w : ℕ → ℕ × ℝ := Nat.rec (0,0) (fun _ p ↦ step p)
  let f (n : ℕ) := (w (n+1)).1
  have large (p) : p.1 < pick p := by
    dsimp [pick]; split_ifs <;> first | exact hup _ | exact hlo _
  refine ⟨f,strictMono_nat_of_lt_succ (fun n ↦ large (w (n+1))),?_⟩
  have sumid (n : ℕ) : ∑ k ∈ Finset.range n, (x (f k)-L) = (w n).2 := by
    induction n with
    | zero => simp [w]
    | succ n ih => rw [sum_range_succ,ih]
  intro n; rw [sumid]; induction n with
  | zero =>
    change |(0:ℝ)| ≤ B; rw [abs_zero]; linarith only [(hxl 0).1,(hxl 0).2]
  | succ n ih =>
    let p := w n
    change |p.2| ≤ B at ih; change |p.2 + (x (pick p)-L)| ≤ B
    obtain ⟨A,C⟩ := abs_le.mp ih
    by_cases hp : p.2 < 0
    · have hx : x (pick p) ∈ Set.Icc L (L + B) := by simp only [pick,hp,ite_true]; exact hxu _
      exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    · have hx : x (pick p) ∈ Set.Icc (L - B) L := by simp only [pick,hp,ite_false]; exact hxl _
      exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩

private lemma mean_of_discrepancy (y : ℕ → ℝ) (L B : ℝ)
    (h : ∀ n, |∑ k ∈ Finset.range n, (y k - L)| ≤ B) : Tendsto (cesaroMean y) atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr; intro ε hε
  have hc := (tendsto_const_div_atTop_nhds_zero_nat B).comp (tendsto_add_atTop_nat 1)
  filter_upwards [hc.eventually_lt_const hε] with n hn
  rw [dist_eq]; change B / ((n+1:ℕ):ℝ) < ε at hn; rw [Nat.cast_add_one] at hn
  have he : cesaroMean y n - L = (∑ i ∈ Finset.range (n+1), (y i-L))/((n:ℝ)+1) := by
    simp only [cesaroMean,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_add_one]
    field_simp
  rw [he,abs_div,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)]
  exact (div_le_div_of_nonneg_right (h _) (by positivity)).trans_lt hn

private lemma le_of_eventual_upper {y : ℕ → ℝ} {c L : ℝ} (h : ∀ᶠ n in atTop, y n ≤ c)
    (hm : Tendsto (cesaroMean y) atTop (𝓝 L)) : L ≤ c := by
  let err (n : ℕ) := max (y n-c) 0
  have he : Tendsto err atTop (𝓝 0) := tendsto_const_nhds.congr' (h.mono fun n hn ↦ by
    dsimp [err]; rw [max_eq_right (sub_nonpos.mpr hn)])
  have HH := le_of_tendsto_of_tendsto' hm ((cesaro_of_tendsto he).const_add c) (fun n ↦ ?_)
  · simpa using HH
  · change cesaroMean y n ≤ c + cesaroMean err n
    have H := Finset.sum_le_sum (s := Finset.range (n+1)) (g := fun i ↦ c+err i) (f := y)
      (fun i _ ↦ by dsimp [err]; linarith only [le_max_left (y i-c) 0])
    simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_add_one] at H
    unfold cesaroMean; rw [div_le_iff₀ (by positivity)]
    field_simp; linarith only [H]

/-- **Every value between two finite cluster points is a rearranged arithmetic-mean limit.**
If $a$ and $b$ are cluster points of a real sequence, every $L$ in $[a,b]$ is the
arithmetic-mean limit of some permutation of all its terms. Arbitrarily large terms
outside neighborhoods of $a$ and $b$ are allowed.

Source: proved here. -/
theorem exists_perm_cesaro_of_cluster_points (x : ℕ → ℝ) {a b L : ℝ}
    (ha : MapClusterPt a atTop x) (hb : MapClusterPt b atTop x) (hL : L ∈ Set.Icc a b) :
    ∃ e : Equiv.Perm ℕ, Tendsto (cesaroMean (x ∘ e)) atTop (𝓝 L) := by
  have endpt {z : ℝ} (hz : MapClusterPt z atTop x) :
      ∃ e : Equiv.Perm ℕ, Tendsto (cesaroMean (x ∘ e)) atTop (𝓝 z) := by
    obtain ⟨f,hf,hh⟩ := hz.tendsto_subseq
    obtain ⟨e,_,_,he⟩ := exists_perm_cesaro_of_injective x f hf.injective Set.univ infinite_univ
      (cesaro_of_tendsto hh)
    exact ⟨e,he⟩
  rcases hL.1.eq_or_lt with h | h; · exact h ▸ endpt ha
  rcases hL.2.eq_or_lt with h' | h'; · exact h' ▸ endpt hb
  let B := b-a+1
  have low := (mapClusterPt_iff_frequently.mp ha) _ (Ioo_mem_nhds (by linarith : a-1 < a) h)
  have high := (mapClusterPt_iff_frequently.mp hb) _ (Ioo_mem_nhds h' (by linarith : b < b+1))
  obtain ⟨f,hf,hs⟩ := exists_subseq_bounded_mean_discrepancy x L B
    (low.mono (fun n hn ↦ ⟨by dsimp [B]; linarith [hn.1],hn.2.le⟩))
    (high.mono (fun n hn ↦ ⟨hn.1.le,by dsimp [B]; linarith [hn.2]⟩))
  obtain ⟨e,_,_,he⟩ := exists_perm_cesaro_of_injective x f hf.injective Set.univ infinite_univ
    (mean_of_discrepancy (x ∘ f) L _ hs)
  exact ⟨e,he⟩

/-- **All attainable arithmetic-mean limits of permutations of a bounded sequence.**
For a bounded real sequence $x$, a real number $L$ occurs as the arithmetic-mean limit
of a permutation of its terms if and only if $\liminf x_n\le L\le\limsup x_n$. Both
endpoints are included, even when no term takes either endpoint value.

Source: proved here. -/
theorem exists_perm_cesaro_iff (x : ℕ → ℝ) (hb : ∃ C, ∀ k, |x k| ≤ C) (L : ℝ) :
    (∃ e : Equiv.Perm ℕ, Tendsto (cesaroMean (x ∘ e)) atTop (𝓝 L)) ↔
      L ∈ Set.Icc (liminf x atTop) (limsup x atTop) := by
  obtain ⟨C,hC⟩ := hb
  have h₁ : BddAbove (range x) := ⟨C,fun _ ⟨k,h⟩ ↦ h ▸ (abs_le.mp (hC k)).2⟩
  have h₂ : BddBelow (range x) := ⟨-C,fun _ ⟨k,h⟩ ↦ h ▸ (abs_le.mp (hC k)).1⟩
  have hu := h₁.isBoundedUnder_of_range (f := atTop)
  have hl := h₂.isBoundedUnder_of_range (f := atTop)
  constructor
  · rintro ⟨e,he⟩
    have ht : Tendsto e atTop atTop := by
      simpa only [Nat.cofinite_eq_atTop] using e.injective.tendsto_cofinite
    constructor
    · by_contra! h; obtain ⟨r,h₃,h₄⟩ := exists_between h
      have H := ht.eventually (eventually_lt_of_lt_liminf h₄ hl)
      have hn : Tendsto (cesaroMean (fun n ↦ -x (e n))) atTop (𝓝 (-L)) := by
        convert he.neg using 1; funext n; simp [cesaroMean, neg_div]
      have H' := le_of_eventual_upper (c := -r) (H.mono fun n hh ↦ neg_le_neg hh.le) hn
      linarith
    · by_contra! h; obtain ⟨r,h₃,h₄⟩ := exists_between h
      have H := ht.eventually (eventually_lt_of_limsup_lt h₃ hu)
      exact h₄.not_ge (le_of_eventual_upper (H.mono fun n hh ↦ hh.le) he)
  · exact exists_perm_cesaro_of_cluster_points x (MapClusterPt.liminf hu.isCoboundedUnder_ge hl)
      (MapClusterPt.limsup hl.isCoboundedUnder_le hu)

end Real
