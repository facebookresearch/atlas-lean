/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Uniform incentive error for a binary outcome rule -/

@[expose] public section
namespace MathlibExt.GameTheory.BinaryMenuError

/-- **Additive incentive error for a binary rule.** Against fixed reports by the other agents,
let $v_i$ be type $i$'s utility for true minus false, before payments, and let $f_i$ say which
outcome the mechanism gives that report. Subtracting a type's false-outcome value changes no
deviation gain. The transfer $p_j$ may depend on the reported type and the tolerance is $ε$.
The rule is compatible when for every type $i$ and every report $j$, including $j=i$, the
value for $i$ of the outcome assigned to $j$ (namely $v_i$ if $f_j$ is true and $0$ otherwise)
minus $p_j$ is at most the truthful net utility of $i$ plus $ε$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 16.4, pp. 297–298, asks for the exact
menu characterization. This normalized binary approximation criterion is defined here. -/
def Compatible {I : Type*} (v : I → ℝ) (f : I → Bool) (p : I → ℝ) (ε : ℝ) : Prop :=
  ∀ i j, (if f j then v i else 0) - p j ≤ (if f i then v i else 0) - p i + ε

/-- **All approximately truthful two-price menus.** Suppose both outcomes occur. Among reports
assigned false the largest value difference is $L$; among those assigned true the smallest
is $H$, with both extrema witnessed. Normalizing the false price to zero, a true price $z$
meets the compatibility condition for every type and every report, including the truthful
one, exactly when $ε≥0$ and $L-ε≤z≤H+ε$; the truthful report gives $ε≥0$. The normalization
is harmless because common price offsets cancel.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 16.4, pp. 297–298, asks about exact
truthfulness. The additive-error interval and its two separate constraints are proved here. -/
theorem price_interval {I : Type*} (v : I → ℝ) (f : I → Bool) (l h : I)
    (fl : f l = false) (fh : f h = true) (low : ∀ i, f i = false → v i ≤ v l)
    (high : ∀ i, f i = true → v h ≤ v i) (z ε : ℝ) :
    Compatible v f (fun i => if f i then z else 0) ε ↔
      0 ≤ ε ∧ z ∈ Set.Icc (v l - ε) (v h + ε) := by
  constructor
  · intro c; have a := c l h; have b := c h l; have d := c l l
    simp [fl, fh] at a b d; exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨pos, a, b⟩ i j
    cases hi : f i <;> cases hj : f j <;> simp only [hi, hj, Bool.false_eq_true,↓reduceIte] <;>
      first | linarith [low i hi] | linarith [high i hi]

/-- **Least possible error, even with report-dependent transfers.** Suppose both outcomes occur,
let $L$ be the attained maximum of $v$ over reports assigned false and $H$ the attained minimum
over reports assigned true. The minimum of the uniform deviation bound over all real payment
functions is $\max(0,(L-H)/2)$. A menu with price difference $(L+H)/2$ achieves it. The truthful
report gives $ε\ge0$, and two opposite deviations give $ε\ge(L-H)/2$, without assuming equal
payments within an outcome class. At positive overlap the optimal two-price spread is unique.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 16.4, pp. 297–298, asks for the exact
menu test. The minimization over transfers and the midpoint certificate are proved here. -/
theorem optimum {I : Type*} (v : I → ℝ) (f : I → Bool) (l h : I)
    (fl : f l = false) (fh : f h = true) (lo : ∀ i, f i = false → v i ≤ v l)
    (hi : ∀ i, f i = true → v h ≤ v i) :
    let e := max 0 ((v l - v h) / 2); let mid := (v l + v h) / 2
    IsLeast {ε : ℝ | ∃ p, Compatible v f p ε} e ∧
      Compatible v f (fun i => if f i then mid else 0) e ∧
      (v h < v l → ∀ z, Compatible v f (fun i => if f i then z else 0) e ↔ z=mid) := by
  intro e mid
  have en : 0 ≤ e := le_max_left ..
  have ew : (v l - v h) / 2 ≤ e := le_max_right ..
  have works := (price_interval v f l h fl fh lo hi mid e).2
    ⟨en, by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  refine ⟨⟨⟨_, works⟩, ?_⟩, works, ?_⟩
  · rintro ε ⟨p, c⟩; have a := c l h; have b := c h l; have d := c l l
    simp [fl, fh] at a b d; exact max_le (by linarith) (by linarith)
  · intro overlap z; constructor
    · intro x; obtain ⟨_, a, b⟩ := (price_interval v f l h fl fh lo hi z e).1 x
      have eq : e=(v l - v h) / 2 := max_eq_right (by linarith)
      dsimp [mid]; linarith
    · rintro rfl; exact works

end MathlibExt.GameTheory.BinaryMenuError
