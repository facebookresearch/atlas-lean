/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive solutions of the power branching equation

The negative power of the survival function linearizes the Bernoulli equation, including
when its linear term vanishes. The spatial critical equation reduces to the same calculation
after taking a first integral.
-/

@[expose] public section

open Set Real

namespace PowerBranching

private theorem const_on_halfLine {f : ℝ → ℝ}
    (h : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt f 0 (Ici 0) x) {t : ℝ} (ht : 0 ≤ t) :
    f t = f 0 := by
  apply constant_of_has_deriv_right_zero (a := 0) (b := t) _ _ t ⟨ht, le_rfl⟩
  · exact fun x hx => ((h x hx.1).continuousWithinAt).mono Icc_subset_Ici_self
  · exact fun x hx => (h x hx.1).mono (Ici_subset_Ici.mpr hx.1)

private theorem negative_power_deriv {y : ℝ → ℝ} {a C d x : ℝ}
    (hx : 0 < y x) (hy : HasDerivWithinAt y (-a * y x - C * y x ^ (d + 1)) (Ici 0) x) :
    HasDerivWithinAt (fun s => y s ^ (-d)) (d * (a * y x ^ (-d) + C)) (Ici 0) x := by
  convert (hy.rpow_const (p := -d) (Or.inl hx.ne')) using 1
  rw [Real.rpow_sub hx, Real.rpow_add hx, Real.rpow_one, Real.rpow_neg hx.le]
  field_simp [hx.ne', (Real.rpow_pos_of_pos hx d).ne'] <;> ring

/-- A positive function $y$ on $[0,\infty)$ with $y(0)=1$ and right-domain derivative
$-C y^{d+1}$ has $y(t)=(1+dCt)^{-1/d}$ for every $t\ge0$, whenever $d\ne0$.
There is no sign restriction on $C$: positivity and global existence are hypotheses here.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §2.1, Proposition 2(b);
positive-solution ODE form derived here. -/
theorem critical_solution {y : ℝ → ℝ} {C d : ℝ} (hd : d ≠ 0) (h0 : y 0 = 1)
    (hpos : ∀ x ∈ Ici (0 : ℝ), 0 < y x)
    (hy : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt y (-C * y x ^ (d + 1)) (Ici 0) x)
    {t : ℝ} (ht : 0 ≤ t) : y t = (1 + d * C * t) ^ (-(d⁻¹)) := by
  have h (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) := negative_power_deriv (a := 0)
    (hpos x hx) (by simpa using hy x hx)
  have hk := const_on_halfLine (f := fun x => y x ^ (-d) - d * C * x) (fun x hx => by
    convert (h x hx).sub (((hasDerivAt_id x).const_mul (d * C)).hasDerivWithinAt) using 1
    simp) ht
  simp only [h0, Real.one_rpow, mul_zero, sub_zero] at hk
  have hu : y t ^ (-d) = 1 + d * C * t := by linarith
  rw [← hu, ← Real.rpow_mul (hpos t ht).le, neg_mul_neg, mul_inv_cancel₀ hd, Real.rpow_one]

/-- Let $a$ and $d$ be nonzero reals and $C$ real. A positive solution on $[0,\infty)$ of
$y'=-ay-Cy^{d+1}$ with $y(0)=1$ satisfies
$y(t)=[e^{-dat}/(1+(C/a)(1-e^{-dat}))]^{1/d}$ for every $t\ge0$.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §2.1, Proposition 2(a,c);
positive-solution ODE form derived here. -/
theorem noncritical_solution {y : ℝ → ℝ} {a C d : ℝ} (ha : a ≠ 0) (hd : d ≠ 0)
    (h0 : y 0 = 1) (hpos : ∀ x ∈ Ici (0 : ℝ), 0 < y x)
    (hy : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt y (-a * y x - C * y x ^ (d + 1)) (Ici 0) x)
    {t : ℝ} (ht : 0 ≤ t) :
    y t = (exp (-d * a * t) / (1 + C / a * (1 - exp (-d * a * t)))) ^ d⁻¹ := by
  let E := fun x : ℝ => exp (-d * a * x)
  have hk := const_on_halfLine (f := fun x => E x * (y x ^ (-d) + C / a)) (fun x hx => by
    have he : HasDerivAt E (E x * (-d * a)) x := by
      simpa [E] using ((hasDerivAt_id x).const_mul (-d * a)).exp
    convert he.hasDerivWithinAt.mul ((negative_power_deriv (hpos x hx) (hy x hx)).add_const
      (C / a)) using 1
    field_simp [ha] <;> ring) ht
  change E t * (y t ^ (-d) + C / a) = E 0 * (y 0 ^ (-d) + C / a) at hk
  simp only [E, h0, mul_zero, Real.exp_zero, Real.one_rpow, one_mul] at hk
  let D := 1 + C / a * (1 - E t)
  have hD : D = E t * y t ^ (-d) := by dsimp [D, E]; linarith
  have hpow : y t ^ d = E t / D := by
    rw [hD, Real.rpow_neg (hpos t ht).le]
    field_simp [(Real.exp_pos (-d * a * t)).ne', (Real.rpow_pos_of_pos (hpos t ht) d).ne']
    all_goals simp [E]
  change y t = (E t / D) ^ d⁻¹
  rw [← hpow, Real.rpow_rpow_inv (hpos t ht).le hd]

/-- For real $b,k,x$ with $1+kx>0$, the second derivative of $x\mapsto(1+kx)^b$ is
$b(b-1)k^2(1+kx)^{b-2}$.

Sources: Derived here by the chain rule for the critical profiles in Avan, Grosjean and
Huillet, arXiv:1402.5389v1, §3, equation (5). -/
theorem second_deriv_affine_power (b k x : ℝ) (hx : 0 < 1 + k * x) :
    deriv (deriv (fun z : ℝ => (1 + k * z) ^ b)) x =
      b * (b - 1) * k ^ 2 * (1 + k * x) ^ (b - 2) := by
  have hbase (z : ℝ) : HasDerivAt (fun u : ℝ => 1 + k * u) k z := by
    simpa using ((hasDerivAt_id z).const_mul k).const_add 1
  have hl : deriv (fun z : ℝ => (1 + k * z) ^ b) =ᶠ[nhds x]
      (fun z : ℝ => k * b * (1 + k * z) ^ (b - 1)) := by
    filter_upwards [(hbase x).continuousAt.tendsto.eventually_const_lt hx] with z hz
    exact ((hbase z).rpow_const (Or.inl hz.ne')).deriv
  rw [hl.deriv_eq]
  have h := (((hbase x).rpow_const (p := b - 1) (Or.inl hx.ne')).const_mul (k * b)).deriv
  rw [h, show b - 1 - 1 = b - 2 by ring]
  ring

end PowerBranching
