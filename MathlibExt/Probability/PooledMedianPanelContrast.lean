/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Contrasts between three-draw median panels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25; §3.5.4, repetition, pp. 68–69. Vadhan analyzes
independent samples and repetition. The mixed-population median contrast, inversion and stability
bound are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PooledMedianPanelContrast

/-- **Below-cutoff probability of a median from a mixed panel.** Two independent draws
have below-cutoff probability $x$ and the third independent draw has probability $y$.
The median crosses the cutoff when both first draws do, or just one does and the third does.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25; §3.5.4, repetition, pp. 68–69. Vadhan analyzes
repetition on independently sampled inputs. The unequal-population median probability is defined
here. -/
def panel (x y : ℝ) := x^2+2*x*(1-x)*y

/-- **The signed contrast of mixed medians separates sources at fixed pooled mass.**
For probabilities in the unit interval, hold their sum fixed and compare the differences
of median probabilities between the two panel compositions. The contrast orders their
signed source gaps strictly. An increase of the gap by $h$ raises the contrast by at least
$h^3/8$. Thus equal sums and contrasts force equal individual probabilities, cutoff by
cutoff, without observing either population separately.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25; §3.5.4, repetition, pp. 68–69. Vadhan considers
independent repetitions. The cubic calibration and stability on each pooled level are proved
here. -/
theorem separate (x y a b : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (pool : x + y = a + b) :
    let C := fun u v ↦ panel u v-panel v u
    (x-y ≤ a-b → (a-b-(x-y))^3 ≤ 8*(C a b-C x y)) ∧
      (C x y < C a b ↔ x-y < a-b) ∧ (C x y=C a b ↔ x=a ∧ y=b) := by
  intro C
  let s := x+y; let u := x-y; let v := a-b
  have s0 : 0 ≤ s := add_nonneg hx.1 hy.1
  have s2 : 0 ≤ 2-s := by dsimp [s]; linarith [hx.2,hy.2]
  have calcDiff : 2*(C a b-C x y)=(v-u)*(s*(2-s)+v^2+v*u+u^2) := by
    dsimp [C,panel,s,u,v]; linear_combination -(a-b)*(2-x-y-a-b)*pool
  have price : ∀ i j : ℝ,i ≤ j → (j-i)^3 ≤
      4*((j-i)*(s*(2-s)+j^2+j*i+i^2)) := by
    intro i j h; nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (i+j)),
      mul_nonneg (sub_nonneg.mpr h) (mul_nonneg s0 s2)]
  have order : C x y < C a b ↔ u < v := by
    constructor
    · intro h; by_contra! rev; have t := price v u rev
      have z : 0 ≤ (u-v)^3 := pow_nonneg (sub_nonneg.mpr rev) _
      nlinarith only [t,z,calcDiff,h]
    · intro h; have t := price u v h.le; have z := pow_pos (sub_pos.mpr h) 3
      nlinarith only [t,z,calcDiff]
  refine ⟨?_,order,?_⟩
  · intro h; have bound := price u v h; change (v-u)^3 ≤ _; nlinarith only [bound,calcDiff]
  constructor
  · intro h; have eq : u=v := by
      rcases lt_trichotomy u v with lt|eq|gt
      · exact ((order.mpr lt).ne h).elim
      · exact eq
      · have t := price v u gt.le; have z := pow_pos (sub_pos.mpr gt) 3
        exfalso; nlinarith only [t,z,calcDiff,h]
    dsimp [u,v] at eq; exact ⟨by linarith,by linarith⟩
  · rintro ⟨rfl,rfl⟩; rfl

end MathlibExt.Probability.PooledMedianPanelContrast
