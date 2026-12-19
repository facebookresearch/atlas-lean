/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Sharp error bounds for contraction iterations

A diameter bound controls the distance to the fixed point directly. A bound on the first step
controls it through the geometric tail. Both bounds can be used at once, and the smaller one
is sharp: one linear contraction on a closed interval realizes equality at every iteration.
-/

public section

open Function Set
open scoped NNReal

namespace ContractingWith

/-- **Joint diameter and first-step bound for a contraction.**
Suppose $f$ is $k$-Lipschitz, $0\le k<1$, on a metric space in which distances are at most $D$.
Let $p$ be a fixed point and $x$ a starting point with $d(x,f(x))\le s$. For $n\ge0$ the error
of the $n$-th iterate is at most $k^n\min\{D,s/(1-k)\}$. Completeness is unnecessary once
$p$ is given.

Source: The first-step estimate is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§7.6, Exercise 7.6.8(a), p. 300, https://www.jirka.org/ra/. Combining it with an independent
bound on the diameter is derived here. -/
theorem dist_iterate_le_joint_bound {X : Type*} [MetricSpace X] {k : ℝ≥0} {f : X → X}
    (hf : ContractingWith k f) {x p : X} (hp : IsFixedPt f p) {D s : ℝ}
    (hD : ∀ a b : X, dist a b ≤ D) (hs : dist x (f x) ≤ s) (n : ℕ) :
    dist (f^[n] x) p ≤ (k : ℝ) ^ n * min D (s / (1 - k)) := by
  have h := (hf.toLipschitzWith.iterate n).dist_le_mul x p
  rw [(hp.iterate n).eq, NNReal.coe_pow] at h
  refine h.trans (mul_le_mul_of_nonneg_left (le_min (hD x p) ?_) (by positivity))
  exact (hf.dist_le_of_fixedPoint x hp).trans (div_le_div_of_nonneg_right hs hf.one_sub_K_pos.le)

/-- **A single interval realizes the sharp contraction bound at every step.**
Fix $0\le k<1$ and nonnegative bounds $D,s$, and put $M=\min\{D,s/(1-k)\}$. On $[0,M]$ there
is a $k$-Lipschitz self-map with a fixed point $p$ and initial point $x$. Every pair of points
has distance at most $D$, the initial step is at most $s$, and the error after $n$ steps is
exactly $k^n M$ for every $n\ge0$. The same witness covers zero bounds and $k=0$.

Source: Derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.6, Exercise 7.6.8(a,b), p. 300,
https://www.jirka.org/ra/, asks for an error estimate and a sufficient iteration count,
not an example attaining simultaneous bounds. -/
theorem exists_interval_attaining_joint_bound (k : ℝ≥0) (hk : k < 1) {D s : ℝ}
    (hD : 0 ≤ D) (hs : 0 ≤ s) :
    let M := min D (s / (1 - k))
    let I := Icc (0 : ℝ) M
    ∃ (f : I → I) (x p : I), ContractingWith k f ∧ IsFixedPt f p ∧
      (∀ a b : I, dist a b ≤ D) ∧ dist x (f x) ≤ s ∧
      ∀ n : ℕ, dist (f^[n] x) p = (k : ℝ) ^ n * M := by
  let M := min D (s / (1 - k))
  have hk' : (k : ℝ) < 1 := NNReal.coe_lt_one.mpr hk
  have hden : 0 < 1 - (k : ℝ) := sub_pos.mpr hk'
  have hM : 0 ≤ M := le_min hD (div_nonneg hs hden.le)
  have hMD : M ≤ D := min_le_left ..
  have hMs : M * (1 - (k : ℝ)) ≤ s := (le_div_iff₀ hden).mp (min_le_right ..)
  let I := Icc (0 : ℝ) M
  let f (t : I) : I := ⟨k * (t : ℝ), mul_nonneg k.2 t.2.1,
    (mul_le_of_le_one_left t.2.1 hk'.le).trans t.2.2⟩
  let x : I := ⟨M, hM, le_rfl⟩
  let p : I := ⟨0, le_rfl, hM⟩
  refine ⟨f, x, p, ⟨hk, LipschitzWith.of_dist_le_mul ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro a b
    change |(k : ℝ) * a - k * b| ≤ (k : ℝ) * |(a : ℝ) - b|
    rw [← mul_sub, abs_mul]
    simp
  · exact Subtype.ext (mul_zero _)
  · intro a b
    change |(a : ℝ) - b| ≤ D
    exact abs_le.mpr ⟨by linarith [a.2.1, b.2.2], by linarith [a.2.2, b.2.1]⟩
  · change |M - (k : ℝ) * M| ≤ s
    rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_of_le_one_left hM hk'.le))]
    linarith only [hMs, show M * (1 - (k : ℝ)) = M - k * M by ring]
  · intro n
    have he (m : ℕ) : ((f^[m] x : I) : ℝ) = (k : ℝ) ^ m * M := by
      induction m with
      | zero => simp [x]
      | succ m ih =>
        rw [iterate_succ_apply']
        change (k : ℝ) * (f^[m] x : I) = _
        rw [ih, pow_succ]; ring
    change |((f^[n] x : I) : ℝ) - 0| = _
    rw [he, sub_zero]
    exact abs_of_nonneg (mul_nonneg (pow_nonneg (NNReal.coe_nonneg k) n) hM)

/-- **Twenty halvings are necessary and sufficient for the uniform fixed-point tolerance.**
For contractions with Lipschitz bound $1/2$ on metric spaces of diameter at most $16$, the
least uniform iteration threshold for error at most $2^{-16}$ is $20$. Starting from any point,
all iterates at or beyond that threshold meet the tolerance relative to any given fixed point.

Source: Finding a sufficient threshold with these constants is posed in Jiří Lebl,
*Basic Analysis I*, v6.3, §7.6, Exercise 7.6.8(b), p. 300, https://www.jirka.org/ra/.
The optimal threshold, including necessity, is derived here. -/
theorem isLeast_uniform_half_contraction_steps :
    IsLeast {N : ℕ | ∀ (X : Type) [MetricSpace X] (f : X → X), ContractingWith (1 / 2) f →
      (∀ a b : X, dist a b ≤ 16) → ∀ x p : X, IsFixedPt f p →
      ∀ n ≥ N, dist (f^[n] x) p ≤ (1 / 2 : ℝ) ^ 16} 20 := by
  constructor
  · intro X _ f hf hD x p hp n hn
    have h := (hf.toLipschitzWith.iterate n).dist_le_mul x p
    rw [(hp.iterate n).eq, NNReal.coe_pow] at h
    have he : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [he] at h
    calc dist (f^[n] x) p ≤ (1 / 2 : ℝ) ^ n * dist x p := h
      _ ≤ (1 / 2 : ℝ) ^ 20 * 16 := mul_le_mul
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) (hD x p) dist_nonneg (by positivity)
      _ = _ := by norm_num
  · intro N hN
    by_contra! h
    obtain ⟨f, x, p, hf, hp, hd, _, he⟩ := exists_interval_attaining_joint_bound
      (1 / 2 : ℝ≥0) (by norm_num) (D := 16) (s := 8) (by norm_num) (by norm_num)
    have hb := hN _ f hf hd x p hp 19 (by omega)
    rw [he] at hb
    norm_num at hb

end ContractingWith
