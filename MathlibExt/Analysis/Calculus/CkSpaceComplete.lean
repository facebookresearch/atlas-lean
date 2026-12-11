/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Completeness of `C^k([0,1])`

For $h$ that is $k$ times continuously differentiable on $[0,1]$ put
$\|h\|_{C^k}=\sum_{i\le k}\sup_{[0,1]}|h^{(i)}|$, with one-sided derivatives at the endpoints
(`iteratedDerivWithin` on $[0,1]$). A Cauchy sequence for this norm has derivatives
$f_n^{(i)}$, $i\le k$, that converge uniformly on $[0,1]$ to continuous limits $L_i$. Passing to
the limit in $f_n^{(i)}(x)=f_n^{(i)}(0)+\int_0^xf_n^{(i+1)}$ gives $L_i(x)=L_i(0)+\int_0^xL_{i+1}$,
so $g=L_0$ is $C^k$ with $g^{(i)}=L_i$ on $[0,1]$, and $f_n\to g$ in the $C^k$ norm.
-/

public section

open Set Filter Topology

namespace CkSpaceComplete

local notation "I" => Icc (0 : ℝ) 1

private theorem bddAbove_abs {φ : ℝ → ℝ} (hφ : ContinuousOn φ I) :
    BddAbove (range fun x : I ↦ |φ x|) := by
  have := (isCompact_Icc.image_of_continuousOn hφ.abs).bddAbove
  rwa [image_eq_range] at this

private instance : Nonempty I := ⟨⟨0, le_rfl, zero_le_one⟩⟩

/-- The fundamental theorem of calculus for the derivatives of a `C^k` function on `[0, 1]`. -/
private theorem iteratedDerivWithin_eq_add_integral {k i : ℕ} {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ k h I) (hi : i < k) {x : ℝ} (hx : x ∈ I) :
    iteratedDerivWithin i h I x =
      iteratedDerivWithin i h I 0 + ∫ t in (0 : ℝ)..x, iteratedDerivWithin (i + 1) h I t := by
  have hU : UniqueDiffOn ℝ I := uniqueDiffOn_Icc_zero_one
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin i h I) I :=
    hh.differentiableOn_iteratedDerivWithin (by exact_mod_cast hi) hU
  have hcont : ContinuousOn (iteratedDerivWithin (i + 1) h I) I :=
    hh.continuousOn_iteratedDerivWithin (by exact_mod_cast hi) hU
  have hsub : uIcc 0 x ⊆ I := by
    rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx.1
    (hdiff.continuousOn.mono (Icc_subset_Icc le_rfl hx.2)) (fun y hy ↦ ?_)
    ((hcont.mono hsub).intervalIntegrable)]
  · ring
  · have hyI : I ∈ 𝓝 y := Icc_mem_nhds hy.1 (hy.2.trans_le hx.2)
    rw [iteratedDerivWithin_succ]
    exact ((hdiff y (mem_of_mem_nhds hyI)).hasDerivWithinAt.hasDerivAt hyI).hasDerivWithinAt

/-- **The space $C^k([0,1])$ is complete.** Let $f_n$ be $k$ times continuously differentiable
on $[0,1]$, and suppose that $(f_n)$ is Cauchy for the norm
$\|h\|_{C^k}=\|h\|_\infty+\|h'\|_\infty+\dots+\|h^{(k)}\|_\infty$ on $[0,1]$, the derivatives
being taken within $[0,1]$. Then there is a function $g$, $k$ times continuously differentiable on
$[0,1]$, with $\|f_n-g\|_{C^k}\to0$.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 18.3, p. 193, for $k\ge1$, with a hint on p. 449 (uniform limits of the
derivatives and integration), https://bass.math.uconn.edu/. The statement for every $k\ge0$ and
the Lean proof are derived here. -/
theorem exists_tendsto_normCk {k : ℕ} {f : ℕ → ℝ → ℝ} (hf : ∀ n, ContDiffOn ℝ k (f n) I)
    (hcauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      ∑ i ∈ Finset.range (k + 1), ⨆ x : I, |iteratedDerivWithin i (f m - f n) I x| < ε) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ k g I ∧
      Tendsto (fun n ↦ ∑ i ∈ Finset.range (k + 1),
        ⨆ x : I, |iteratedDerivWithin i (f n - g) I x|) atTop (𝓝 0) := by
  have hU : UniqueDiffOn ℝ I := uniqueDiffOn_Icc_zero_one
  set D : ℕ → (ℝ → ℝ) → ℝ → ℝ := fun i h ↦ iteratedDerivWithin i h I with hD
  -- derivatives of differences, and the pieces of the norm
  have hsubD : ∀ {h₁ h₂ : ℝ → ℝ}, ContDiffOn ℝ k h₁ I → ContDiffOn ℝ k h₂ I → ∀ i ≤ k,
      ∀ x ∈ I, D i (h₁ - h₂) x = D i h₁ x - D i h₂ x := fun h₁ h₂ i hi x hx ↦
    iteratedDerivWithin_sub hx hU ((h₁ x hx).of_le (by exact_mod_cast hi))
      ((h₂ x hx).of_le (by exact_mod_cast hi))
  have hpiece : ∀ {h : ℝ → ℝ}, ContDiffOn ℝ k h I → ∀ i ≤ k, ∀ x ∈ I,
      |D i h x| ≤ ∑ j ∈ Finset.range (k + 1), ⨆ y : I, |D j h y| := fun {h} hh i hi x hx ↦ by
    have hb : ∀ j ≤ k, BddAbove (range fun y : I ↦ |D j h y|) := fun j hj ↦
      bddAbove_abs (hh.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) hU)
    have h0 : ∀ j ∈ Finset.range (k + 1), 0 ≤ ⨆ y : I, |D j h y| := fun j hj ↦
      (abs_nonneg _).trans (le_ciSup (hb j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        ⟨0, le_rfl, zero_le_one⟩)
    calc |D i h x| ≤ ⨆ y : I, |D i h y| := le_ciSup (hb i hi) ⟨x, hx⟩
      _ ≤ _ := Finset.single_le_sum h0 (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hdiffC : ∀ m n, ContDiffOn ℝ k (f m - f n) I := fun m n ↦ (hf m).sub (hf n)
  have hbound : ∀ m n, ∀ i ≤ k, ∀ x ∈ I, |D i (f m) x - D i (f n) x| ≤
      ∑ j ∈ Finset.range (k + 1), ⨆ y : I, |D j (f m - f n) y| := fun m n i hi x hx ↦ by
    rw [← hsubD (hf m) (hf n) i hi x hx]; exact hpiece (hdiffC m n) i hi x hx
  -- pointwise limits of the derivatives
  have hcs : ∀ i ≤ k, ∀ x ∈ I, CauchySeq fun n ↦ D i (f n) x := fun i hi x hx ↦ by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    exact ⟨N, fun n hn ↦ by
      rw [Real.dist_eq]; exact (hbound n N i hi x hx).trans_lt (hN n hn N le_rfl)⟩
  set L : ℕ → ℝ → ℝ := fun i x ↦ limUnder atTop fun n ↦ D i (f n) x with hL
  have hlim : ∀ i ≤ k, ∀ x ∈ I, Tendsto (fun n ↦ D i (f n) x) atTop (𝓝 (L i x)) :=
    fun i hi x hx ↦ (hcs i hi x hx).tendsto_limUnder
  have hunif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ i ≤ k, ∀ x ∈ I, |D i (f n) x - L i x| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun n hn i hi x hx ↦ ?_⟩
    refine le_of_tendsto (((hlim i hi x hx).const_sub (D i (f n) x)).abs)
      (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
    exact ((hbound n m i hi x hx).trans_lt (hN n hn m hm)).le
  have hcontL : ∀ i ≤ k, ContinuousOn (L i) I := fun i hi ↦ by
    refine TendstoUniformlyOn.continuousOn (F := fun n ↦ D i (f n)) (p := atTop) ?_
      (Eventually.of_forall fun n ↦ (hf n).continuousOn_iteratedDerivWithin
        (by exact_mod_cast hi) hU).frequently
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hunif (ε / 2) (by positivity)
    refine eventually_atTop.mpr ⟨N, fun n hn x hx ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    exact (hN n hn i hi x hx).trans_lt (by linarith)
  -- the limits satisfy the integral relations
  have hint : ∀ i < k, ∀ x ∈ I, L i x = L i 0 + ∫ t in (0 : ℝ)..x, L (i + 1) t := by
    intro i hi x hx
    have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
    have hsub : uIcc 0 x ⊆ I := by
      rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2
    have hcI : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..x, D (i + 1) (f n) t) atTop
        (𝓝 (∫ t in (0 : ℝ)..x, L (i + 1) t)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := hunif (ε / 2) (by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm, ← intervalIntegral.integral_sub
        ((((hf n).continuousOn_iteratedDerivWithin (by exact_mod_cast hi) hU).mono
          hsub).intervalIntegrable) (((hcontL (i + 1) hi).mono hsub).intervalIntegrable)]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
        (f := fun t ↦ D (i + 1) (f n) t - L (i + 1) t) (C := ε / 2) fun t ht ↦
          hN n hn (i + 1) hi t (hsub (uIoc_subset_uIcc ht))
      refine this.trans_lt ?_
      rw [sub_zero, abs_of_nonneg hx.1]
      nlinarith [hx.2]
    have hrel : ∀ n, D i (f n) x = D i (f n) 0 + ∫ t in (0 : ℝ)..x, D (i + 1) (f n) t :=
      fun n ↦ iteratedDerivWithin_eq_add_integral (hf n) hi hx
    exact tendsto_nhds_unique (hlim i hi.le x hx)
      (((hlim i hi.le 0 h0I).add hcI).congr fun n ↦ (hrel n).symm)
  -- hence each limit is differentiable within `[0, 1]` with derivative the next one
  have hderL : ∀ i < k, ∀ x ∈ I, HasDerivWithinAt (L i) (L (i + 1) x) I x := by
    intro i hi x hx
    set E : ℝ → ℝ := IccExtend zero_le_one fun y : I ↦ L (i + 1) y
    have hE : Continuous E :=
      (continuousOn_iff_continuous_domRestrict.mp (hcontL (i + 1) hi)).Icc_extend'
    have hEL : ∀ y ∈ I, E y = L (i + 1) y := fun y hy ↦ IccExtend_of_mem _ _ hy
    have hd : HasDerivAt (fun u ↦ L i 0 + ∫ t in (0 : ℝ)..u, E t) (E x) x :=
      (intervalIntegral.integral_hasDerivAt_right (hE.intervalIntegrable _ _)
        (hE.stronglyMeasurableAtFilter _ _) hE.continuousAt).const_add _
    have hcongr : ∀ y ∈ I, L i y = L i 0 + ∫ t in (0 : ℝ)..y, E t := fun y hy ↦ by
      rw [hint i hi y hy]
      congr 1
      refine intervalIntegral.integral_congr fun t ht ↦ (hEL t ?_).symm
      rw [uIcc_of_le hy.1] at ht
      exact ⟨ht.1, ht.2.trans hy.2⟩
    rw [← hEL x hx]
    exact hd.hasDerivWithinAt.congr hcongr (hcongr x hx)
  set g := L 0
  have hDg : ∀ i ≤ k, EqOn (D i g) (L i) I := by
    intro i
    induction i with
    | zero => intro _ x _; simp [hD, g]
    | succ i ih =>
      intro hi x hx
      have hik : i < k := hi
      simp only [hD, iteratedDerivWithin_succ]
      rw [derivWithin_congr (ih hik.le) (ih hik.le hx)]
      exact (hderL i hik x hx).derivWithin (hU x hx)
  have hg : ContDiffOn ℝ k g I := by
    have := (contDiffOn_iff_continuousOn_differentiableOn_deriv (n := (k : ℕ∞)) hU).mpr
      ⟨fun m hm ↦ (hcontL m (by exact_mod_cast hm)).congr (hDg m (by exact_mod_cast hm)),
        fun m hm x hx ↦ by
          have hmk : m < k := by exact_mod_cast hm
          exact ((hderL m hmk x hx).differentiableWithinAt).congr (hDg m hmk.le)
            (hDg m hmk.le hx)⟩
    exact_mod_cast this
  refine ⟨g, hg, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hunif (ε / (k + 2)) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hterm : ∀ i ∈ Finset.range (k + 1), ⨆ x : I, |D i (f n - g) x| ≤ ε / (k + 2) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine ciSup_le fun x ↦ ?_
    rw [hsubD (hf n) hg i hik x x.2, hDg i hik x.2]
    exact hN n hn i hik x x.2
  have hnn : ∀ i ∈ Finset.range (k + 1), 0 ≤ ⨆ x : I, |D i (f n - g) x| := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (abs_nonneg _).trans (le_ciSup (bddAbove_abs
      (((hf n).sub hg).continuousOn_iteratedDerivWithin (by exact_mod_cast hik) hU))
      ⟨0, le_rfl, zero_le_one⟩)
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg hnn)]
  calc _ ≤ ((k + 1 : ℕ) : ℝ) * (ε / (k + 2)) := hsum
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      push_cast; nlinarith

end CkSpaceComplete
