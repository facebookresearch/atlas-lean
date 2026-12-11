/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.ArcsinTaylorSeries
public import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Filter MathlibExt.Analysis.SpecialFunctions.ArcsinTaylorSeries
open scoped Topology

/-- **An explicit Wallis bound controls each odd weight of the normalized arcsine series.**
At degree $k=2j+1$ the coefficient is $w=(2/\pi)\binom{2j}j/(4^j k)$.
After multiplication by $k\sqrt k$, it lies between $(2/\pi)^{3/2}$ and that same
constant times $\sqrt{1+1/k}$. In particular the rescaled odd weights tend to the
lower constant. The series is the normalized arcsine curve, not a finite majority table.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.27(a), p. 137, with the coefficient formula in (5.9)–(5.10),
p. 122. The exercise asks for the sharp leading constant and a relative O(1/k) bound. The finite
upper factor √(1+1/k) at every odd k and the normalized limit are proved here; finite-
dimensional majority weights are not identified by this result. -/
theorem arcsine_weight_wallis_bounds :
    let k := fun j : ℕ => (2*j+1:ℝ)
    let a := fun j : ℕ => (2/π)*centralBinomialCoeff j/k j
    let C := (2/π)*sqrt (2/π)
    (∀ t ∈ Set.Ioo (-1:ℝ) 1, (∑' j : ℕ, a j*t^(2*j+1)) = (2/π)*arcsin t) ∧
      (∀ j, C ≤ k j*sqrt (k j)*a j ∧ k j*sqrt (k j)*a j ≤ C*sqrt (1+1/k j)) ∧
        Tendsto (fun j => k j*sqrt (k j)*a j) atTop (𝓝 C) := by
  intro k a C
  have kp j : 0<k j := by dsimp [k]; positivity
  have identity j : (sqrt (k j)*centralBinomialCoeff j)^2*Wallis.W j=1 := by
    have ch := Nat.choose_mul_factorial_mul_factorial (n := 2*j) (k := j) (by omega)
    rw [show 2*j-j=j by omega] at ch
    have c : ((2*j).choose j:ℝ)*j.factorial*j.factorial=(2*j).factorial := by exact_mod_cast ch
    rw [mul_pow,sq_sqrt (kp j).le,Wallis.W_eq_factorial_ratio]; dsimp [centralBinomialCoeff,k]
    rw [show 4*j=(2*j)*2 by ring,pow_mul, ← c]
    have nz : ((2*j).choose j:ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (show j≤2*j by omega)).ne'
    field_simp [nz]
    rw [pow_mul,pow_mul]
  have key j : k j*sqrt (k j)*a j=(2/π)*sqrt ((Wallis.W j)⁻¹) := by
    have sq : (sqrt (k j)*centralBinomialCoeff j)^2=(Wallis.W j)⁻¹ := by
      rw [← one_div]; exact (eq_div_iff (Wallis.W_pos j).ne').mpr (identity j)
    have pos := mul_nonneg (sqrt_nonneg (k j)) (centralBinomialCoeff_nonneg j)
    rw [← sq,sqrt_sq pos]; dsimp only [a]; field_simp [(kp j).ne']
  refine ⟨?_,?_,?_⟩
  · intro t ht; rw [← arcsinSeries_eq_arcsin ht,arcsinSeries,← tsum_mul_left]
    congr 1; funext j; dsimp [a,k]; push_cast; ring
  · intro j; rw [key]; have pp := pi_pos; have wp := Wallis.W_pos j
    constructor
    · dsimp only [C]; gcongr; rw [← one_div]
      exact (div_le_div_iff₀ pp wp).mpr (by linarith [Wallis.W_le j])
    · have lower := Wallis.le_W j
      have ub : (Wallis.W j)⁻¹ ≤ (2/π)*(1+1/k j) := by
        have l : (k j/(k j+1))*(π/2) ≤ Wallis.W j := by convert lower using 1; dsimp [k]; ring
        have p := kp j; have p' : 0 < k j+1 := by linarith
        field_simp [p.ne',p'.ne',pp.ne',wp.ne'] at l ⊢; linarith only [l]
      dsimp only [C]; rw [mul_assoc,← sqrt_mul (by positivity : 0≤2/π)]; gcongr
  · have l := Wallis.tendsto_W_nhds_pi_div_two.inv₀ pi_div_two_pos.ne' |>.sqrt
    simp_rw [key]; simpa [C,inv_div] using l.const_mul (2/π)

end MathlibExt.Complexity
