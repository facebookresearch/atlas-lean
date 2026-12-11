/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Completeness of the Hölder space on `[0, 1]`

For $\alpha>0$ the Hölder norm of $f:[0,1]\to\mathbb R$ is $\sup|f|+[f]_\alpha$, where
$[f]_\alpha$ is the least constant $C$ with $|f(x)-f(y)|\le C|x-y|^\alpha$ (Mathlib's
`nnHolderNorm`). A Cauchy sequence for this norm is uniformly Cauchy, so it converges pointwise
to some $g$. Letting $m\to\infty$ in $|(f_n-f_m)(x)-(f_n-f_m)(y)|\le\varepsilon|x-y|^\alpha$ and in
$|f_n-f_m|\le\varepsilon$ shows that $f_n-g$ is Hölder with small norm, so $g$ is Hölder and the
sequence converges to it.
-/

public section

open Set Filter Topology NNReal

namespace HolderSpaceComplete

local notation "I" => Icc (0 : ℝ) 1

private theorem holderWith_of_dist_le {C r : ℝ≥0} {h : I → ℝ}
    (H : ∀ x y, dist (h x) (h y) ≤ C * dist x y ^ (r : ℝ)) : HolderWith C r h := by
  intro x y
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg r),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
  exact ENNReal.ofReal_le_ofReal (H x y)

private theorem dist_le_of_memHolder {r : ℝ≥0} {h : I → ℝ} (hm : MemHolder r h) (x y : I) :
    dist (h x) (h y) ≤ nnHolderNorm r h * dist x y ^ (r : ℝ) :=
  (holderOnWith_univ.mpr hm.holderWith).dist_le (mem_univ x) (mem_univ y)

private theorem bddAbove_abs {r : ℝ≥0} (hr0 : 0 < r) {h : I → ℝ} (hm : MemHolder r h) :
    BddAbove (range fun x ↦ |h x|) :=
  (isCompact_range (hm.holderWith.continuous hr0).abs).bddAbove

/-- **The Hölder space $C^\alpha([0,1])$ is complete.** Let $\alpha>0$ and let
$f_n:[0,1]\to\mathbb R$ be $\alpha$-Hölder functions forming a Cauchy sequence for the norm
$\|h\|_{C^\alpha}=\sup|h|+[h]_\alpha$, where $[h]_\alpha$ is the best Hölder constant. Then there
is an $\alpha$-Hölder function $g$ with $\|f_n-g\|_{C^\alpha}\to0$.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 18.4, p. 193, for $0<\alpha<1$, with a hint on pp. 449–450 (equicontinuity and a
uniformly convergent subsequence), https://bass.math.uconn.edu/. The statement for every
$\alpha>0$ and the Lean proof, which uses uniform Cauchyness instead of a subsequence, are derived
here. -/
theorem exists_tendsto_holderNorm {r : ℝ≥0} (hr0 : 0 < r) {f : ℕ → I → ℝ}
    (hf : ∀ n, MemHolder r (f n))
    (hcauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      (⨆ x, |f m x - f n x|) + (nnHolderNorm r (f m - f n) : ℝ) < ε) :
    ∃ g : I → ℝ, MemHolder r g ∧
      Tendsto (fun n ↦ (⨆ x, |f n x - g x|) + (nnHolderNorm r (f n - g) : ℝ)) atTop (𝓝 0) := by
  have hdiff : ∀ m n, MemHolder r (f m - f n) := fun m n ↦ by
    simpa [sub_eq_add_neg] using (hf m).add ((hf n).smul (c := (-1 : ℝ)))
  -- the two pieces of the norm are each bounded by it
  have hsup : ∀ m n x, |f m x - f n x| ≤ ⨆ x, |f m x - f n x| := fun m n x ↦
    le_ciSup (f := fun x ↦ |f m x - f n x|) (by simpa using bddAbove_abs hr0 (hdiff m n)) x
  have hsup0 : ∀ m n, 0 ≤ ⨆ x, |f m x - f n x| := fun m n ↦
    (abs_nonneg _).trans (hsup m n ⟨0, le_rfl, zero_le_one⟩)
  -- pointwise limit
  have hpt : ∀ x, CauchySeq fun n ↦ f n x := fun x ↦ by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have := hN n hn N le_rfl
    linarith [hsup n N x, NNReal.coe_nonneg (nnHolderNorm r (f n - f N))]
  choose g hg using fun x ↦ cauchySeq_tendsto_of_complete (hpt x)
  -- for large `n`, both pieces of the distance to `g` are at most `ε`
  have hclose : ∀ ε > 0, ∃ N, ∀ n ≥ N, (∀ x, |f n x - g x| ≤ ε) ∧
      ∀ x y, dist ((f n - g) x) ((f n - g) y) ≤ ε * dist x y ^ (r : ℝ) := by
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun n hn ↦ ⟨fun x ↦ ?_, fun x y ↦ ?_⟩⟩
    · have hlim : Tendsto (fun m ↦ |f n x - f m x|) atTop (𝓝 |f n x - g x|) :=
        ((hg x).const_sub _).abs
      refine le_of_tendsto hlim (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
      have := hN n hn m hm
      linarith [hsup n m x, NNReal.coe_nonneg (nnHolderNorm r (f n - f m))]
    · have hlim : Tendsto (fun m ↦ dist ((f n - f m) x) ((f n - f m) y)) atTop
          (𝓝 (dist ((f n - g) x) ((f n - g) y))) :=
        (((hg x).const_sub _).dist ((hg y).const_sub _))
      refine le_of_tendsto hlim (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
      have h1 := dist_le_of_memHolder (hdiff n m) x y
      have h2 : (nnHolderNorm r (f n - f m) : ℝ) ≤ ε := by
        have := hN n hn m hm; linarith [hsup0 n m]
      exact h1.trans (by gcongr)
  have hmemg : ∀ ε > 0, ∃ N, ∀ n ≥ N, MemHolder r (f n - g) ∧
      (nnHolderNorm r (f n - g) : ℝ) ≤ ε ∧ (⨆ x, |f n x - g x|) ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hclose ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hH : HolderWith ⟨ε, hε.le⟩ r (f n - g) := holderWith_of_dist_le (hN n hn).2
    exact ⟨hH.memHolder, by exact_mod_cast hH.nnholderNorm_le,
      ciSup_le fun x ↦ (hN n hn).1 x⟩
  obtain ⟨N₁, hN₁⟩ := hmemg 1 one_pos
  refine ⟨g, ?_, ?_⟩
  · have := (hf N₁).add (((hN₁ N₁ le_rfl).1).smul (c := (-1 : ℝ)))
    simpa using this
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hmemg (ε / 3) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hm, h1, h2⟩ := hN n hn
    have hb : BddAbove (range fun x ↦ |f n x - g x|) := by simpa using bddAbove_abs hr0 hm
    have h0 : 0 ≤ ⨆ x, |f n x - g x| :=
      (abs_nonneg _).trans (le_ciSup hb ⟨0, le_rfl, zero_le_one⟩)
    have h3 : (0 : ℝ) ≤ nnHolderNorm r (f n - g) := NNReal.coe_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg h0 h3)]
    linarith

end HolderSpaceComplete
