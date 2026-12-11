/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **Minimax squared error from one randomized-response bit has two noise regimes.**
A Bernoulli bit with unknown success probability $p$ is independently flipped with
probability $(1-k)/2$, where $0\le k\le1$ is known. Estimate the original bias from the one
reported bit, with unrestricted real-valued estimates. Report $1/2-d$ or $1/2+d$, where
$d=k/2$ for $2k^2\le1$ and $d=1/(4k)$ otherwise. In the first regime the exact minimax
risk is $(1-k^2)/4$; in the second it is $1/(16k^2)$. No asymmetric pair of reported
estimates improves this guarantee. The higher-information regime equalizes all biases,
whereas the lower-information regime has worst cases at the endpoints.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.7, pp. 662–663, asks for minimax estimation of a coin bias
from uncensored tosses. The one-bit randomized-response observation and its change of optimal
rule with the noise level are derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem noisy_single_flip_minimax (k : ℝ) (hk : k ∈ Set.Icc (0 : ℝ) 1) :
    let q := fun p : ℝ => 1/2+k*(p-1/2)
    let R := fun x y p => (1-q p)*(x-p)^2 + q p*(y-p)^2
    let d := if 2*k^2 ≤ 1 then k/2 else 1/(4*k)
    let V := if 2*k^2 ≤ 1 then (1-k^2)/4 else 1/(16*k^2)
    IsLeast {z : ℝ | ∃ x y, ∀ p ∈ Set.Icc (0:ℝ) 1, R x y p ≤ z} V ∧
      (∀ p ∈ Set.Icc (0:ℝ) 1, R (1/2-d) (1/2+d) p ≤ V) ∧
      (1 < 2*k^2 → ∀ p : ℝ, R (1/2-d) (1/2+d) p = V) := by
  intro q R d V
  have symm (u p : ℝ) : R (1/2-u) (1/2+u) p = u^2+(1-4*k*u)*(p-1/2)^2 := by
    dsimp only [R,q]; ring
  have lower (x y z : ℝ) (bound : ∀ p ∈ Set.Icc (0:ℝ) 1, R x y p ≤ z) :
      ((y-x)/2)^2 ≤ z ∧ ((y-x)/2)^2+1/4-k*((y-x)/2) ≤ z := by
    have a := bound 0 ⟨le_rfl,zero_le_one⟩; have b := bound 1 ⟨zero_le_one,le_rfl⟩
    have c := bound (1/2) ⟨by norm_num,by norm_num⟩
    dsimp only [R,q] at a b c
    constructor <;> nlinarith only [a,b,c,sq_nonneg ((x+y-1)/2)]
  have equal (h : 1 < 2*k^2) (p : ℝ) : R (1/2-d) (1/2+d) p = V := by
    have kp : k ≠ 0 := by intro e; rw [e] at h; norm_num at h
    rw [symm]; dsimp only [d,V]; simp only [ite_eq_right (not_le.mpr h)]; field_simp [kp]; ring
  have up (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) : R (1/2-d) (1/2+d) p ≤ V := by
    by_cases h : 2*k^2 ≤ 1
    · rw [symm]; dsimp only [d,V]; rw [ite_eq_left h,ite_eq_left h]
      have sq : (p-1/2)^2 ≤ 1/4 := by nlinarith only [mul_nonneg hp.1 (sub_nonneg.mpr hp.2)]
      nlinarith only [mul_le_mul_of_nonneg_left sq (sub_nonneg.mpr h)]
    · exact (equal (lt_of_not_ge h) p).le
  refine ⟨⟨⟨1/2-d,1/2+d,up⟩,?_⟩,up,equal⟩
  rintro z ⟨x,y,all⟩; obtain ⟨center,ends⟩ := lower x y z all
  let u := (y-x)/2; change u^2 ≤ z at center; change u^2+1/4-k*u ≤ z at ends
  by_cases h : 2*k^2 ≤ 1
  · dsimp only [V]; rw [ite_eq_left h]; nlinarith only [ends,sq_nonneg (u-k/2)]
  · have kp : 0 < k := lt_of_le_of_ne hk.1 (fun e => by rw [←e] at h; norm_num at h)
    let v := 1/(4*k)
    have pos : 0 < v := by dsimp only [v]; positivity
    have vv : v^2 = V := by dsimp only [v,V]; rw [ite_eq_right h]; field_simp [kp.ne']; ring
    have prod : v*k=1/4 := by dsimp only [v]; field_simp
    have gap : 2*v ≤ k := by dsimp only [v]; apply (le_of_lt ?_); field_simp [kp]; nlinarith
    rw [←vv]; by_cases large : v ≤ u
    · exact (pow_le_pow_left₀ pos.le large 2).trans center
    · have diff := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (le_of_not_ge large))
          (show u+v-k ≤ 0 by linarith)
      nlinarith only [diff,ends,prod]

end InformationTheory
