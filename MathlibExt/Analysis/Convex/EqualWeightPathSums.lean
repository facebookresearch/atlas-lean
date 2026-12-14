/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import MathlibExt.Analysis.Convex.BrouwerFixedPoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Module

/-!
# Equal-weight samples on paths with independent chords

Move a fixed number of equal-weight samples along a path, one sample at a time. The difference
between their mean and the corresponding chord point is the deviation of the single moving
sample from its chord, divided by the sample count. For a finite family of continuous paths
whose chords form a real basis, a coordinatewise margin gives exact realization of targets by
the sum of such means. The sample count may differ between paths.
-/

public section
noncomputable section

open Set Finset Filter Metric
open scoped Topology

namespace MathlibExt.PathSampling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Mean of equal-weight samples moving successively along one path.**
For $n$ samples of a real-parameter map $p$, start sample $j$ at parameter zero and move it
through the unit interval as $ns$ goes from $j$ to $j+1$, keeping it at one afterwards
($j=0,\ldots,n-1$). Average their values. At most one parameter is strictly between the
endpoints. With zero samples the formula gives zero.

Source: defined here. -/
@[expose] def sweptMean (p : ℝ → E) (n : ℕ) (s : ℝ) : E :=
  (n : ℝ)⁻¹ • ∑ j ∈ range n, p (min 1 (max 0 ((n : ℝ) * s - j)))

private abbrev slot (u : ℝ) (j : ℕ) := min 1 (max 0 (u-j))
private abbrev chord (p : ℝ → E) (t : ℝ) := p 0 + t • (p 1 - p 0)
private abbrev err (p : ℝ → E) (t : ℝ) := p t - chord p t

private lemma slot_mem (u : ℝ) (j : ℕ) : slot u j ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩

private lemma slots_sum (n : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) n) :
    ∑ j ∈ range n, slot u j = u := by
  have eq j : slot u j = min u ((j+1 : ℕ) : ℝ) - min u j := by
    simp only [slot, Nat.cast_add, Nat.cast_one, min_def, max_def]; split_ifs <;> linarith
  simp_rw [eq]; rw [sum_range_sub (fun j : ℕ ↦ min u (j : ℝ)) n]
  simp [min_eq_left hu.2, min_eq_right hu.1]

private lemma active_slot {u : ℝ} (hu : 0 ≤ u) : slot u ⌊u⌋₊ = u - ⌊u⌋₊ := by
  have hi : u - (⌊u⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one u]
  simp only [slot, max_eq_right (sub_nonneg.mpr (Nat.floor_le hu)), min_eq_right hi]

private lemma sum_err (p : ℝ → E) (n : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) n) :
    ∑ j ∈ range n, err p (slot u j) = err p (u - ⌊u⌋₊) := by
  have e0 : err p 0 = 0 := by simp [err, chord]
  have e1 : err p 1 = 0 := by simp [err, chord]
  rw [← active_slot hu.1]; apply sum_eq_single
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with lt | gt
    · have bound : ((j+1 : ℕ) : ℝ) ≤ u := (Nat.cast_le.mpr lt).trans (Nat.floor_le hu.1)
      push_cast at bound; rw [show slot u j = 1 by simp [slot, max_eq_right (by linarith : 0 ≤ u-j),
          min_eq_left (by linarith : 1 ≤ u-j)], e1]
    · have bound := (Nat.floor_lt hu.1).mp gt
      simp [slot, max_eq_left (by linarith : u-j ≤ 0), e0]
  · intro h; have le : n ≤ ⌊u⌋₊ := Nat.le_of_not_gt (mt mem_range.mpr h)
    have eq : u = (⌊u⌋₊ : ℝ) := le_antisymm (hu.2.trans (Nat.cast_le.mpr le)) (Nat.floor_le hu.1)
    rw [active_slot hu.1, sub_eq_zero.mpr eq, e0]

/-- **Only the fractional sample contributes to the error from the chord.**
In a real normed space let $p$ be any path parametrization, not necessarily continuous. At
$s\in[0,1]$ consider $n>0$ equal-weight samples moved successively as in the swept mean.
Write $L(t)=p(0)+t(p(1)-p(0))$ and $q=ns-\lfloor ns\rfloor$. Their mean minus $L(s)$ is
exactly $(p(q)-L(q))/n$, including when $ns$ is an integer.

Source: proved here. -/
theorem sweptMean_sub_chord (p : ℝ → E) {n : ℕ} (hn : n ≠ 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    let q := (n : ℝ) * s - ⌊(n : ℝ) * s⌋₊
    sweptMean p n s - (p 0 + s • (p 1 - p 0)) = (n : ℝ)⁻¹ • (p q - (p 0 + q • (p 1 - p 0))) := by
  let u := (n : ℝ)*s
  have hu : u ∈ Icc (0 : ℝ) n := ⟨mul_nonneg (Nat.cast_nonneg _) hs.1,
    mul_le_of_le_one_right (Nat.cast_nonneg _) hs.2⟩
  have nc : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have lines : (∑ j ∈ range n, chord p (slot u j)) = (n : ℝ) • p 0 + u • (p 1-p 0) := by
    simp only [chord, sum_add_distrib, sum_const, card_range, ← sum_smul, slots_sum n hu,
      Nat.cast_smul_eq_nsmul]
  change (n : ℝ)⁻¹ • (∑ j ∈ range n, p (slot u j)) - chord p s = (n : ℝ)⁻¹ • err p (u-⌊u⌋₊)
  rw [← sum_err p n hu]; dsimp only [err]; rw [sum_sub_distrib, lines, smul_sub, smul_add,
    smul_smul, smul_smul, inv_mul_cancel₀ nc, one_smul]; dsimp only [u, chord]
  rw [inv_mul_cancel_left₀ nc]

private lemma continuous_mean (p : ℝ → E) (hp : ContinuousOn p (Icc (0 : ℝ) 1)) (n : ℕ) :
    Continuous (sweptMean p n) := by
  apply Continuous.const_smul; apply continuous_finsetSum; intro j _
  exact hp.comp_continuous (by fun_prop) (fun s ↦ slot_mem ((n:ℝ)*s) j)

/-- **An inner parallelotope is filled exactly by equal-weight path samples.**
Take finitely many continuous parametrizations $p_i:[0,1]\to E$ in a real normed space. Suppose
the chords $d_i=p_i(1)-p_i(0)$ form a basis, with coordinate synthesis map $A z=\sum_i z_i d_i$.
Choose a positive sample count $n_i$ on each path. Let $C_{ij}$ bound the absolute $j$th chord
coordinate of $p_i(t)-p_i(0)-t d_i$ throughout the unit interval, and put
$m_j=\sum_i C_{ij}/n_i$. For every target coordinate vector $v$ satisfying
$m_j\le v_j\le 1-m_j$ for all $j$, there are parameters $s_i\in[0,1]$ whose swept means sum
to $\sum_i p_i(0)+A v$. Thus each path supplies exactly $n_i$ equally weighted samples,
at most one of them away from its endpoints. No differentiability or injectivity is required.

Source: proved here. -/
theorem realize_interior {ι : Type*} [Fintype ι] (p : ι → ℝ → E)
    (hp : ∀ i, ContinuousOn (p i) (Icc 0 1)) (A : (ι → ℝ) ≃L[ℝ] E)
    (basis : ∀ z, A z = ∑ i, z i • (p i 1 - p i 0)) (n : ι → ℕ) (hn : ∀ i, n i ≠ 0)
    (C : ι → ι → ℝ) (bound : ∀ i t, t ∈ Icc (0 : ℝ) 1 → ∀ j,
      |A.symm (p i t - (p i 0 + t • (p i 1 - p i 0))) j| ≤ C i j)
    (v : ι → ℝ) (margin : ∀ j, v j ∈ Icc (∑ i, C i j / n i) (1 - ∑ i, C i j / n i)) :
    ∃ s : ι → ℝ, (∀ i, s i ∈ Icc (0 : ℝ) 1) ∧
      ∑ i, sweptMean (p i) (n i) (s i) = (∑ i, p i 0) + A v := by
  classical
  let S := Icc (0 : ι → ℝ) (fun _ ↦ 1)
  let M (s : ι → ℝ) := ∑ i, sweptMean (p i) (n i) (s i)
  let a := ∑ i, p i 0
  let H (s : ι → ℝ) := A.symm (M s - a)
  have cm : Continuous M := continuous_finsetSum _ fun i _ ↦
    (continuous_mean (p i) (hp i) (n i)).comp (continuous_apply i)
  have ch : Continuous H := A.symm.continuous.comp (cm.sub continuous_const)
  have error (s : ι → ℝ) (hs : s ∈ S) (j : ι) : |H s j - s j| ≤ ∑ i, C i j / n i := by
    have eq : H s - s = ∑ i, A.symm (sweptMean (p i) (n i) (s i) - chord (p i) (s i)) := by
      apply A.injective; rw [map_sub, map_sum, basis s]; simp only [H, A.apply_symm_apply, chord,
        sum_sub_distrib, sum_add_distrib, M, a]; abel
    have coords := congrFun eq j
    change H s j - s j = _ at coords
    rw [Finset.sum_apply j univ (fun i ↦ A.symm (sweptMean (p i) (n i) (s i) - chord (p i) (s i)))]
      at coords
    rw [coords]
    apply (abs_sum_le_sum_abs ..).trans; apply sum_le_sum; intro i _
    have si : s i ∈ Icc (0:ℝ) 1 := ⟨hs.1 i, hs.2 i⟩
    let u := (n i : ℝ) * s i
    have pos : 0 ≤ u := mul_nonneg (Nat.cast_nonneg _) si.1
    have frac : u-⌊u⌋₊ ∈ Icc (0 : ℝ) 1 := active_slot pos ▸ slot_mem u ⌊u⌋₊
    rw [sweptMean_sub_chord _ (hn i) si, map_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (n i : ℝ)⁻¹), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (bound i _ frac j) (by positivity)
  let T (s : ι → ℝ) := v + (s-H s)
  have in_box : MapsTo T S S := by
    intro s hs; constructor <;> intro j
    · change 0 ≤ v j + (s j - H s j); linarith [(abs_le.mp (error s hs j)).2, (margin j).1]
    · change v j + (s j - H s j) ≤ 1; linarith [(abs_le.mp (error s hs j)).1, (margin j).2]
  have cT : Continuous T := continuous_const.add (continuous_id.sub ch)
  obtain ⟨s, hs, fixed⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint
    (K := S) (f := T) isCompact_Icc (convex_Icc (𝕜 := ℝ) (0 : ι → ℝ) (fun _ ↦ 1))
    ⟨0, le_rfl, fun _ ↦ zero_le_one⟩ cT.continuousOn in_box
  have eq : H s = v := by
    funext j; have e := congrFun fixed j; change v j + (s j - H s j) = s j at e; linarith
  have final := congrArg A eq; change A (A.symm (M s-a)) = A v at final
  rw [A.apply_symm_apply] at final
  exact ⟨s, fun i ↦ ⟨hs.1 i, hs.2 i⟩, by change M s = a + A v; rw [← final]; abel⟩

/-- **One threshold suffices for all targets in a trimmed chord parallelotope.**
Suppose finitely many continuous paths in a real normed space have chords forming a basis,
with synthesis map $A$. Fix $\delta>0$. There is a positive integer $N$ such that any choice
of sample counts $n_i\ge N$ works simultaneously for the entire target box: for each vector
$v$ with coordinates in $[\delta,1-\delta]$, the translated point $\sum_i p_i(0)+Av$ is a sum
of swept means with those counts. The parameters may depend on the counts and the target.

Source: proved here. -/
theorem uniform_threshold {ι : Type*} [Fintype ι] (p : ι → ℝ → E)
    (hp : ∀ i, ContinuousOn (p i) (Icc 0 1)) (A : (ι → ℝ) ≃L[ℝ] E)
    (basis : ∀ z, A z = ∑ i, z i • (p i 1 - p i 0)) {δ : ℝ} (hd : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ι → ℕ, (∀ i, N ≤ n i) → ∀ v : ι → ℝ,
      (∀ j, v j ∈ Icc δ (1-δ)) → ∃ s : ι → ℝ, (∀ i, s i ∈ Icc (0 : ℝ) 1) ∧
        ∑ i, sweptMean (p i) (n i) (s i) = (∑ i, p i 0) + A v := by
  classical
  have bounded (i : ι) : ∃ c : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ‖A.symm (err (p i) t)‖ ≤ c := by
    have ce : ContinuousOn (fun t ↦ err (p i) t) (Icc (0 : ℝ) 1) :=
      (hp i).sub (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    obtain ⟨c, hc⟩ := isCompact_Icc.bddAbove_image (A.symm.continuous.comp_continuousOn ce).norm
    exact ⟨c, fun t ht ↦ hc (mem_image_of_mem _ ht)⟩
  choose C hC using bounded
  have pos i : 0 ≤ C i := (norm_nonneg _).trans (hC i 0 (by norm_num))
  obtain ⟨k, hk⟩ := exists_nat_gt ((∑ i, C i) / δ)
  refine ⟨k+1, Nat.succ_pos _, fun n counts v hv ↦ ?_⟩
  have budget : ∑ i, C i / n i ≤ δ := by
    calc _ ≤ ∑ i, C i / ((k+1 : ℕ) : ℝ) := by
           apply sum_le_sum; intro i _
           exact div_le_div_of_nonneg_left (pos i) (by positivity) (by exact_mod_cast counts i)
         _ = (∑ i, C i) / ((k+1 : ℕ) : ℝ) := by simp only [div_eq_mul_inv, Finset.sum_mul]
         _ ≤ δ := by
           apply (div_le_iff₀ (by positivity)).mpr; push_cast; nlinarith [(div_lt_iff₀ hd).mp hk]
  apply realize_interior p hp A basis n (fun i ↦ by have := counts i; omega) (fun i _ ↦ C i)
  · intro i t ht j; exact (norm_le_pi_norm (A.symm (err (p i) t)) j).trans (hC i t ht)
  · intro j; exact ⟨budget.trans (hv j).1, by linarith [(hv j).2]⟩

end MathlibExt.PathSampling
