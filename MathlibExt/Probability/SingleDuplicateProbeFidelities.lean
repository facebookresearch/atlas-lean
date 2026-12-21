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
# Noisy probes with a hidden repeated draw

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Algorithm 2.24, p. 24. Vadhan estimates a population mean from oracle queries. The
repeated-draw channel and identifiability statement are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.SingleDuplicateProbeFidelities

/-- **Pair reading for noisy signs when the underlying draw is sometimes reused.**
For real $m$, $r$, $s$ and $w$ this is the real polynomial $rs\,(m^2+w(1-m^2))$, where $w$ is
the reuse weight. Read probabilistically, with $m$ a sign mean, $w\in[0,1]$ the chance that the
two probes reuse one draw, and $r$, $s$ the fidelities of two independent sign errors: two
different draws have product mean $m^2$, a repeated sign has square one, and each sign error
multiplies the product mean by its fidelity. The definition is the polynomial; it does not
assume this model.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Algorithm 2.24, p. 24. Vadhan samples oracle values to estimate a mean. This paired
readout with possible reuse is defined here. -/
def pair (m r s w : ℝ) := r*s*(m^2+w*(1-m^2))

/-- **A single hidden duplication calibrates three independently noisy probes.**
Take real parameters with $m\ne0$ and $m^2\ne1$, both fidelity triples $(r,s,t)$ and $(R,S,T)$
positive, and both weight triples $(x,y,z)$ and $(X,Y,Z)$ summing to one. Then the six readings
$mr$, $ms$, $mt$, `pair m r s x`, `pair m s t y` and `pair m t r z` agree with the corresponding
readings of the second list exactly when all seven parameters agree. Read probabilistically: one
of the three pairs, named cyclically, shares its draw with chances $x$, $y$, $z$, all draws not
shared are independent with common sign mean $m$, and the six readings are the three individual
means and the three distinct pair moments. The theorem proves the algebraic equivalence, not
this model.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Algorithm 2.24, p. 24. Vadhan estimates a population mean from sampled values. The
six-moment identification for a deliberately duplicated draw is proved here. -/
theorem identify (m M r s t R S T x y z X Y Z : ℝ) (bias : m ≠ 0) (interior : m ^ 2 ≠ 1)
    (pos : 0 < r ∧ 0 < s ∧ 0 < t) (alt : 0 < R ∧ 0 < S ∧ 0 < T)
    (total : x + y + z = 1) (other : X + Y + Z = 1) :
    (m*r=M*R ∧ m*s=M*S ∧ m*t=M*T ∧ pair m r s x=pair M R S X ∧
      pair m s t y=pair M S T Y ∧ pair m t r z=pair M T R Z) ↔
      m=M ∧ r=R ∧ s=S ∧ t=T ∧ x=X ∧ y=Y ∧ z=Z := by
  constructor
  · rintro ⟨a,b,c,p,q,v⟩
    have ratio (r s R S x X : ℝ) (pr : r≠0) (ps : s≠0) (a : m*r=M*R) (b : m*s=M*S)
        (p : pair m r s x=pair M R S X) : M^2*x*(1-m^2)=m^2*X*(1-M^2) := by
      have scale : m^2*(r*s)=M^2*(R*S) := by linear_combination m*r*b+M*S*a
      dsimp only [pair] at p
      apply mul_left_cancel₀ (mul_ne_zero pr ps)
      linear_combination M^2*p-(M^2+X*(1-M^2))*scale
    have l := ratio _ _ _ _ _ _ pos.1.ne' pos.2.1.ne' a b p
    have j := ratio _ _ _ _ _ _ pos.2.1.ne' pos.2.2.ne' b c q
    have k := ratio _ _ _ _ _ _ pos.2.2.ne' pos.1.ne' c a v
    have sq : M^2=m^2 := by
      linear_combination l+j+k-M^2*(1-m^2)*total+m^2*(1-M^2)*other
    have sign : M=m := by
      have h : (M-m)*(M+m)=0 := by linear_combination sq
      rcases mul_eq_zero.mp h with e|e
      · exact sub_eq_zero.mp e
      · have zz : m*(r+R)=0 := by linear_combination a+R*e
        exact ((mul_ne_zero bias (add_pos pos.1 alt.1).ne') zz).elim
    subst M; have e := mul_left_cancel₀ bias a; subst R; have f := mul_left_cancel₀ bias b; subst S
    have g := mul_left_cancel₀ bias c; subst T
    have cancel (u w : ℝ) (eq : m^2*u*(1-m^2)=m^2*w*(1-m^2)) : u=w :=
      mul_left_cancel₀ (pow_ne_zero 2 bias) (mul_right_cancel₀ (sub_ne_zero.mpr interior.symm) eq)
    exact ⟨rfl,rfl,rfl,rfl,cancel _ _ l,cancel _ _ j,cancel _ _ k⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end MathlibExt.Probability.SingleDuplicateProbeFidelities
