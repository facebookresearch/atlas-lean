/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FunctionalAnalysis.CesaroOperator
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Scalar transformations preserving convergence of arithmetic means

A binary sequence alone cannot distinguish a map from the affine interpolant through its
two values. A third value suffices: alternate constant blocks and balanced binary blocks
with the same mean. A chord defect is then multiplied by a block frequency that does not
converge. No continuity, measurability, or boundedness of the scalar map is needed.
-/

public section

open Filter Finset Topology Set
open MathlibExt.Analysis.FunctionalAnalysis.CesaroOperator

namespace Real

private noncomputable abbrev av (x : ℕ → ℝ) (n : ℕ) := (∑ i ∈ Finset.range n, x i) / n

private lemma conv_iff (x : ℕ → ℝ) (L : ℝ) :
    Tendsto (cesaroMean x) atTop (𝓝 L) ↔ Tendsto (av x) atTop (𝓝 L) := by
  rw [← tendsto_add_atTop_iff_nat 1 (f := av x)]; simp only [av,Nat.cast_add_one]; rfl

private lemma affine_av (x : ℕ → ℝ) (a b : ℝ) {n : ℕ} (hn : 0 < n) :
    av (fun i ↦ a*x i + b) n = a * av x n + b := by
  simp only [av, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  field_simp

private def mask (i : ℕ) : ℕ := if Nat.log 2 i % 2 = 0 then 1 else 0
private abbrev count (n : ℕ) := ∑ i ∈ Finset.range n, mask i
private noncomputable abbrev freq (n : ℕ) := (count n : ℝ) / n

private lemma count_block (j : ℕ) : count (2^j + 2^j) = count (2^j) +
    2^j * (if j % 2 = 0 then 1 else 0) := by
  rw [count, sum_range_add]; congr 1
  have H (i : ℕ) (hi : i ∈ Finset.range (2^j)) : mask (2^j + i) = if j % 2 = 0 then 1 else 0 := by
    have h := Finset.mem_range.mp hi
    rw [mask, Nat.log_eq_of_pow_le_of_lt_pow (show 2^j ≤ 2^j+i by omega)
      (show 2^j+i < 2^(j+1) by rw [pow_succ]; omega)]
  rw [sum_congr rfl H]; simp

private lemma not_freq (L : ℝ) : ¬ Tendsto freq atTop (𝓝 L) := by
  intro H
  have block (p : ℕ → ℕ) (hp : Tendsto p atTop atTop) :
      Tendsto (fun k ↦ 2 * freq (p k + p k) - freq (p k)) atTop (𝓝 L) := by
    have hpp : Tendsto (fun k ↦ p k + p k) atTop atTop := tendsto_atTop_mono (fun k ↦ by omega) hp
    simpa only [Function.comp_def, show 2*L-L = L by ring] using
      (((H.comp hpp).const_mul 2).sub (H.comp hp))
  have h (j : ℕ) : 2 * freq (2^j + 2^j) - freq (2^j) = if j % 2 = 0 then 1 else 0 := by
    unfold freq; rw [count_block]; push_cast; split_ifs <;> simp_all <;> field_simp <;> ring
  have hp (b : ℕ) : Tendsto (fun k : ℕ ↦ 2^(2*k+b)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp
      (tendsto_atTop_mono (f := id) (fun k ↦ by dsimp; omega) tendsto_id)
  have h₁ := block _ (hp 0); have h₀ := block _ (hp 1)
  simp only [h, Nat.add_zero, Nat.mul_mod_right, ite_true] at h₁
  have he : ∀ k : ℕ, ¬ (2*k+1)%2 = 0 := by omega
  simp only [h,he,ite_false] at h₀
  exact one_ne_zero ((tendsto_nhds_unique tendsto_const_nhds h₁).trans
    (tendsto_nhds_unique h₀ tendsto_const_nhds))

private noncomputable abbrev ones (t : ℝ) (n : ℕ) := ⌊t * (count n : ℝ)⌋₊
private noncomputable def code (t : ℝ) (n : ℕ) : ℝ :=
  if mask n = 0 then t else if ones t (n+1) = ones t n then 0 else 1

private lemma floor_step {t : ℝ} (ht : t ∈ Set.Icc 0 1) {n : ℕ} (hm : mask n = 1) :
    ones t (n+1) = ones t n ∨ ones t (n+1) = ones t n + 1 := by
  have he : count (n+1) = count n + 1 := by rw [count,sum_range_succ,hm]
  have ha : 0 ≤ t*(count n:ℝ) := mul_nonneg ht.1 (Nat.cast_nonneg _)
  have hl : ones t n ≤ ones t (n+1) := Nat.floor_mono (mul_le_mul_of_nonneg_left
    (by exact_mod_cast (show count n ≤ count (n+1) by omega)) ht.1)
  have hu : ones t (n+1) ≤ ones t n + 1 := by
    rw [← Nat.floor_add_one ha]; apply Nat.floor_mono
    rw [he,Nat.cast_add_one,mul_add,mul_one]; linarith only [ht.2]
  omega

private lemma code_sum (t : ℝ) (ht : t ∈ Set.Icc 0 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, code t i = ((n:ℝ) - count n)*t + ones t n := by
  induction n with
  | zero => simp [count,ones]
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_add_one]
    by_cases h : mask n = 0
    · have hc : count (n+1) = count n := by rw [count,sum_range_succ,h,add_zero]
      simp only [code,h,ite_true,ones,hc]; ring
    · have hm : mask n = 1 := by unfold mask at h ⊢; split_ifs at * <;> simp_all
      have hc : count (n+1) = count n + 1 := by rw [count,sum_range_succ,hm]
      rcases floor_step ht hm with he | he
      · simp only [code,h,ite_false,he,ite_true,hc,Nat.cast_add_one]; ring
      · simp only [code,h,ite_false,he,Nat.succ_ne_self,hc,Nat.cast_add_one]; ring

private lemma code_mean (t : ℝ) (ht : t ∈ Set.Icc 0 1) : Tendsto (av (code t)) atTop (𝓝 t) := by
  apply Metric.tendsto_nhds.mpr; intro ε hε
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually_lt_const hε] with n hn he
  rw [dist_eq,abs_lt]; unfold av; rw [code_sum _ ht]
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl := Nat.floor_le (mul_nonneg ht.1 (Nat.cast_nonneg (count n)))
  have hu := Nat.lt_floor_add_one (t * (count n : ℝ))
  change (ones t n : ℝ) ≤ _ at hl; change _ < (ones t n : ℝ) + 1 at hu
  have hεn := (div_lt_iff₀ hpos).mp he
  constructor
  · apply lt_sub_iff_add_lt.mpr; rw [lt_div_iff₀ hpos]; nlinarith
  · apply sub_lt_iff_lt_add.mpr; rw [div_lt_iff₀ hpos]; nlinarith

private lemma affine_limit {x : ℕ → ℝ} {L : ℝ} (hx : Tendsto (cesaroMean x) atTop (𝓝 L))
    (a b : ℝ) : Tendsto (cesaroMean (fun i ↦ a * x i + b)) atTop (𝓝 (a * L + b)) := by
  apply (conv_iff ..).mpr; apply ((((conv_iff ..).mp hx).const_mul a).add_const b).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn; exact (affine_av x a b hn).symm

private lemma transformed (g : ℝ → ℝ) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    let a := g 1 - g 0
    let b := g 0
    let d := g t - (a*t+b)
    av (g ∘ code t) n = a * av (code t) n + b + d - d * freq n := by
  intro a b d
  have e (i : ℕ) : g (code t i) = a * code t i + b + d - d * (mask i : ℝ) := by
    by_cases h : mask i = 0
    · simp [code,h,d]
    · have hm : mask i = 1 := by unfold mask at h ⊢; split_ifs at * <;> simp_all
      by_cases hi : ones t (i+1) = ones t i
      · simp [code,hm,hi,a,b]
      · simp [code,hm,hi,a,b]
  unfold av freq count
  simp only [Function.comp_apply,e,sum_sub_distrib,sum_add_distrib,← mul_sum,
    sum_const,card_range,nsmul_eq_mul,Nat.cast_sum]
  field_simp

/-- **A three-valued sequence testing one chord of every scalar transformation.**
For each $t$ in $[0,1]$ there is one sequence taking values in $\{0,t,1\}$ whose arithmetic
means converge to $t$. For every function $g:\mathbb R\to\mathbb R$, the means after
applying $g$ converge to some real number if and only if $g(t)=(1-t)g(0)+tg(1)$.
The test sequence depends on $t$ but not on $g$.

Source: proved here. -/
theorem exists_three_value_cesaro_test (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    ∃ x : ℕ → ℝ, (∀ n, x n ∈ ({0,t,1} : Set ℝ)) ∧ Tendsto (cesaroMean x) atTop (𝓝 t) ∧
      ∀ g : ℝ → ℝ, (∃ L : ℝ, Tendsto (cesaroMean (g ∘ x)) atTop (𝓝 L)) ↔
        g t = (1-t)*g 0 + t*g 1 := by
  refine ⟨code t, fun n ↦ ?_, (conv_iff ..).mpr (code_mean t ht), fun g ↦ ?_⟩
  · unfold code; split_ifs <;> simp
  let a := g 1 - g 0
  let b := g 0
  let d := g t - (a*t+b)
  have he (n : ℕ) (hn : 0 < n) : av (g ∘ code t) n = a * av (code t) n + b + d - d * freq n :=
    transformed g t hn
  have hbase := (((code_mean t ht).const_mul a).add_const b).add_const d
  constructor
  · rintro ⟨L,h⟩; by_contra! hne
    have hd : d ≠ 0 := by dsimp [d,a,b]; intro h; apply hne; linarith
    apply not_freq ((a*t+b+d-L)/d)
    apply ((hbase.sub ((conv_iff ..).mp h)).div_const d).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [he n hn]; field_simp; ring
  · intro h; have hd : d = 0 := by dsimp [a,b,d]; linarith
    refine ⟨_,(conv_iff ..).mpr (hbase.congr' ?_)⟩
    filter_upwards [eventually_gt_atTop 0] with n hn; rw [he n hn,hd]; ring

/-- **Every scalar transformation preserves Cesàro convergence of two-valued sequences.**
If a real sequence uses only values $u$ and $v$, and its arithmetic means converge,
then after any real scalar transformation its arithmetic means still converge. This also
covers $u=v$ and does not require that both values occur.

Source: proved here. -/
theorem exists_cesaro_limit_of_two_values (g : ℝ → ℝ) (u v : ℝ) (x : ℕ → ℝ)
    (hx : ∀ n, x n = u ∨ x n = v) {L : ℝ} (hm : Tendsto (cesaroMean x) atTop (𝓝 L)) :
    ∃ M, Tendsto (cesaroMean (g ∘ x)) atTop (𝓝 M) := by
  let a := (g v - g u)/(v-u)
  let b := g u - a*u
  have he : g ∘ x = fun n ↦ a*x n+b := by
    funext n; change g (x n) = _; rcases hx n with h | h <;> rw [h]
    · dsimp [b]; ring
    · by_cases huv : v = u
      · rw [huv]; dsimp [b]; ring
      · dsimp [a,b]; field_simp [sub_ne_zero.mpr huv]; ring
  exact ⟨a*L+b, he ▸ affine_limit hm a b⟩

private lemma chord_of_preserves {S : Set ℝ} {g : ℝ → ℝ}
    (h : ∀ x : ℕ → ℝ, (∀ n, x n ∈ S) → (∃ L, Tendsto (cesaroMean x) atTop (𝓝 L)) →
      ∃ M, Tendsto (cesaroMean (g ∘ x)) atTop (𝓝 M))
    {u t v : ℝ} (hu : u ∈ S) (ht : t ∈ S) (hv : v ∈ S) (huv : u < v) (hut : u ≤ t) (htv : t ≤ v) :
    (g t - g u)*(v-u) = (g v - g u)*(t-u) := by
  let r := (t-u)/(v-u)
  have hpos := sub_pos.mpr huv
  have hr : r ∈ Set.Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr hut) hpos.le,
    (div_le_one hpos).mpr (sub_le_sub_right htv _)⟩
  let f (z : ℝ) := (v-u)*z + u
  have hfr : f r = t := by dsimp [f,r]; field_simp; ring
  obtain ⟨x,hx,hm,H⟩ := exists_three_value_cesaro_test r hr
  have hx' (n : ℕ) : f (x n) ∈ S := by
    rcases hx n with e | e | e
    · rw [e]; simpa [f] using hu
    · rwa [e,hfr]
    · have e' : x n = 1 := e; rw [e']; simpa [f] using hv
  have hh := (H (g ∘ f)).mp (h (f ∘ x) hx' ⟨_,affine_limit hm (v-u) u⟩)
  simp only [Function.comp_apply,hfr] at hh
  have hf0 : f 0 = u := by simp [f]
  have hf1 : f 1 = v := by simp [f]
  rw [hf0,hf1] at hh; dsimp [r] at hh; field_simp at hh; linarith

/-- **Cesàro convergence preservers on an arbitrary real alphabet.**
For any set $S$ of allowed real values, a scalar map preserves existence of an arithmetic
mean limit for all $S$-valued sequences if and only if it agrees with an affine function
on $S$. The set may be disconnected, unbounded, or empty, and the map need not be
continuous. Agreement on $S$ imposes no restriction outside $S$.

Source: proved here. -/
theorem preserves_cesaro_convergence_on_iff (S : Set ℝ) (g : ℝ → ℝ) :
    (∀ x : ℕ → ℝ, (∀ n, x n ∈ S) → (∃ L, Tendsto (cesaroMean x) atTop (𝓝 L)) →
      ∃ M, Tendsto (cesaroMean (g ∘ x)) atTop (𝓝 M)) ↔ ∃ a b : ℝ, ∀ t ∈ S, g t = a*t+b := by
  constructor
  · intro h; by_cases H : ∃ u ∈ S, ∃ v ∈ S, u < v
    · obtain ⟨u,hu,v,hv,huv⟩ := H
      let a := (g v-g u)/(v-u)
      refine ⟨a,g u-a*u,fun t ht ↦ ?_⟩
      have eq : (g t-g u)*(v-u) = (g v-g u)*(t-u) := by
        rcases lt_or_ge t u with htu | hut
        · linarith only [chord_of_preserves h ht hu hv (htu.trans huv) htu.le huv.le]
        rcases le_or_gt t v with htv | hvt
        · exact chord_of_preserves h hu ht hv huv hut htv
        · linarith only [chord_of_preserves h hu hv ht (huv.trans hvt) huv.le hvt.le]
      dsimp [a]; field_simp [sub_ne_zero.mpr huv.ne']; linarith only [eq]
    · by_cases hn : S.Nonempty
      · obtain ⟨u,hu⟩ := hn; refine ⟨0,g u, fun t ht ↦ ?_⟩
        have he : t = u := le_antisymm (le_of_not_gt fun h ↦ H ⟨u,hu,t,ht,h⟩)
          (le_of_not_gt fun h ↦ H ⟨t,ht,u,hu,h⟩)
        simp [he]
      · exact ⟨0,0,fun t ht ↦ (hn ⟨t,ht⟩).elim⟩
  · rintro ⟨a,b,h⟩ x hx ⟨L,hL⟩
    have he : g ∘ x = fun n ↦ a*x n+b := funext (fun n ↦ h (x n) (hx n))
    exact ⟨a*L+b,he ▸ affine_limit hL a b⟩

end Real
