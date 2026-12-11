/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Sharp endpoint bounds for Lipschitz functions on the unit interval

Comparing with the nearer endpoint bounds the graph by a tent. If its peak is reached,
comparison with the midpoint gives the opposite bound at every other point.
-/

public section

open Set
open scoped NNReal

namespace Real

variable {K : ℝ≥0} {f : ℝ → ℝ}

/-- **Sharp height bound for Lipschitz functions with zero endpoint values.**
Let $f$ be real-valued and $K$-Lipschitz on $[0,1]$, where $K\ge0$ and $f(0)=f(1)=0$.
For every $x\in[0,1]$, both $|f(x)|\le K\min(x,1-x)$ and $|f(x)|\le K/2$ hold.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §3.4, Exercise 3.4.14, p. 144,
https://www.jirka.org/ra/. The exercise asks for the uniform bound; the estimate in
terms of the distance to the nearer endpoint is derived here. -/
theorem abs_le_tent_and_half_of_zero_endpoints (hf : LipschitzOnWith K f (Icc 0 1))
    (h₀ : f 0 = 0) (h₁ : f 1 = 0) {x : ℝ} (hx : x ∈ Icc 0 1) :
    |f x| ≤ K * min x (1 - x) ∧ |f x| ≤ K / 2 := by
  have hl : |f x| ≤ K * x := by
    simpa only [Real.dist_eq, h₀, sub_zero, abs_of_nonneg hx.1] using
      hf.dist_le_mul x hx 0 (by norm_num [mem_Icc])
  have hr : |f x| ≤ K * (1 - x) := by
    simpa only [Real.dist_eq, h₁, sub_zero, abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub] using
      hf.dist_le_mul x hx 1 (by norm_num [mem_Icc])
  constructor
  · rcases le_total x (1 - x) with hx' | hx'
    · rwa [min_eq_left hx']
    · rwa [min_eq_right hx']
  · linarith [hl, hr]

/-- **Attainment of half the Lipschitz constant.**
For every $K\ge0$ there exists a continuous $f:\mathbb R\to\mathbb R$ which is
$K$-Lipschitz on $[0,1]$, satisfies $f(0)=f(1)=0$, and has $|f(x)|=K/2$ for some
$x\in[0,1]$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §3.4, Exercise 3.4.14, p. 144,
https://www.jirka.org/ra/. The exercise asks for an attaining example on the interval;
the example constructed here is continuous on the whole line. -/
theorem exists_lipschitz_zero_endpoints_attaining_half (K : ℝ≥0) :
    ∃ f : ℝ → ℝ, Continuous f ∧ LipschitzOnWith K f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 0 ∧
      ∃ x ∈ Icc (0 : ℝ) 1, |f x| = K / 2 := by
  let g (x : ℝ) := min x (1 - x)
  have href : LipschitzWith 1 (fun x : ℝ ↦ 1 - x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, show 1 - x - (1 - y) = -(x - y) by ring,
      abs_neg, le_refl]
  have hg : LipschitzWith 1 g := by
    simpa [g] using (LipschitzWith.id (α := ℝ)).min href
  let f (x : ℝ) := (K : ℝ) * g x
  have hf : LipschitzWith K f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hg' := hg.dist_le_mul x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hg'
    simpa [f, Real.dist_eq, ← mul_sub, abs_mul] using mul_le_mul_of_nonneg_left hg' K.2
  refine ⟨f, hf.continuous, hf.lipschitzOnWith, by norm_num [f, g], by norm_num [f, g],
    1 / 2, by norm_num [mem_Icc], ?_⟩
  norm_num [f, g, abs_of_nonneg K.2, abs_mul, div_eq_mul_inv]

private lemma eq_tent_of_midpoint (hf : LipschitzOnWith K f (Icc 0 1)) (h₀ : f 0 = 0)
    (h₁ : f 1 = 0) (hc : f (1 / 2) = K / 2) :
    EqOn f (fun y : ℝ ↦ K * min y (1 - y)) (Icc 0 1) := by
  intro y hy
  have hu := (le_abs_self (f y)).trans (abs_le_tent_and_half_of_zero_endpoints hf h₀ h₁ hy).1
  refine le_antisymm hu ?_
  have hd := hf.dist_le_mul (1 / 2) (by norm_num [mem_Icc]) y hy
  simp only [Real.dist_eq, hc] at hd
  have hl := (le_abs_self _).trans hd
  change (K : ℝ) * min y (1 - y) ≤ f y
  by_cases h : y ≤ 1 / 2
  · rw [min_eq_left (by linarith : y ≤ 1 - y)]
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hl
    linarith
  · rw [min_eq_right (by linarith : 1 - y ≤ y)]
    rw [abs_of_nonpos (by linarith : 1 / 2 - y ≤ 0)] at hl
    linarith

/-- **Equality in the Lipschitz endpoint bound.**
Let $K>0$ and let $f$ be real-valued and $K$-Lipschitz on $[0,1]$, with $f(0)=f(1)=0$.
For $x\in[0,1]$, the equality $|f(x)|=K/2$ holds if and only if $x=1/2$ and on the
entire interval $f$ is either $y\mapsto K\min(y,1-y)$ or its negative.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §3.4, Exercise 3.4.14, p. 144,
https://www.jirka.org/ra/. The exercise asks for an example of equality; the
classification of all equality cases for positive $K$ is derived here. -/
theorem abs_eq_half_iff_midpoint_and_signed_tent (hK : 0 < K)
    (hf : LipschitzOnWith K f (Icc 0 1)) (h₀ : f 0 = 0) (h₁ : f 1 = 0)
    {x : ℝ} (hx : x ∈ Icc 0 1) : |f x| = K / 2 ↔ x = 1 / 2 ∧
      (EqOn f (fun y : ℝ ↦ K * min y (1 - y)) (Icc 0 1) ∨
       EqOn f (fun y : ℝ ↦ -(K * min y (1 - y))) (Icc 0 1)) := by
  constructor
  · intro he
    have hu := (abs_le_tent_and_half_of_zero_endpoints hf h₀ h₁ hx).1
    have hmin : (1 / 2 : ℝ) ≤ min x (1 - x) := by
      apply (mul_le_mul_iff_right₀ (show 0 < (K : ℝ) from hK)).mp
      rw [he] at hu
      linarith
    obtain ⟨hl, hr⟩ := le_min_iff.mp hmin
    have hmid : x = 1 / 2 := by linarith
    subst x
    refine ⟨rfl, ?_⟩
    rcases (abs_eq (by positivity)).mp he with hp | hn
    · exact Or.inl (eq_tent_of_midpoint hf h₀ h₁ hp)
    · have hf' : LipschitzOnWith K (fun z ↦ -f z) (Icc 0 1) := by
        apply LipschitzOnWith.of_dist_le_mul
        intro u hu v hv
        simpa only [Real.dist_eq, neg_sub_neg, abs_sub_comm (f v) (f u)] using
          hf.dist_le_mul u hu v hv
      have ht := eq_tent_of_midpoint hf' (by simp [h₀]) (by simp [h₁]) (by rw [hn, neg_neg])
      right
      intro y hy
      have h := ht hy
      dsimp at h ⊢
      linarith
  · rintro ⟨rfl, hp | hn⟩
    · rw [hp hx]; norm_num [abs_mul, div_eq_mul_inv]
    · rw [hn hx]; norm_num [abs_mul, div_eq_mul_inv]

end Real
