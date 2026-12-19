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
# A nonstationary unordered endpoint alias

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes directed transition probabilities. The
unordered-pair experiment and the second fit with its admissibility interval are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.UnorderedBinaryEndpointAlias

/-- **Raw positive coincidence and discordance in a binary walk.** The initial
positive mass is $u$, the stationary positive mass is $p$, and the other eigenvalue
is $s$. The readout keeps the positive-positive mass at time one and the unoriented
disagreement probabilities at times one and two, not three full transition tables.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan gives the transition-matrix model of a directed
walk. These unordered endpoint readings are defined here. -/
def panel (u p s : ℝ) :=
  let d := (u*(1-p)+(1-u)*p)*(1-s)
  (u*(p+(1-p)*s),d,(1+s)*d)

/-- **An affine exchange is the only nontrivial unordered-endpoint ambiguity.**
Take an interior initial law, an interior stationary law, and positive persistence
strictly below one. Equality of the three raw readings identifies persistence. The
ordered pair of masses is either unchanged or exchanged after the displayed change
of scale. The second candidate is interior exactly on the stated open interval for
initial mass, and coincides with the first exactly at the given fixed point.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes binary transitions as part of the
general walk formalism. The endpoint alias and its admissibility for this three-reading
experiment are derived here. -/
theorem fibers (u p s U P S : ℝ) (hu : 0 < u ∧ u < 1) (hp : 0 < p ∧ p < 1)
    (hs : 0 < s ∧ s < 1) :
    let v := (s+(1-s)*p)/(1+s); let w := ((1+s)*u-s)/(1-s)
    (panel u p s=panel U P S ↔ s=S ∧ ((u=U ∧ p=P) ∨ (U=v ∧ P=w))) ∧
      ((0<v ∧ v<1 ∧ 0<w ∧ w<1) ↔ s<(1+s)*u ∧ (1+s)*u<1) ∧ ((u=v ∧ p=w) ↔ u=v) := by
  intro v w
  have l : 0<1+s := by linarith only [hs.1]
  have r := sub_pos.mpr hs.2
  have V : v*(1+s)=s+(1-s)*p := div_mul_cancel₀ _ l.ne'
  have W : w*(1-s)=(1+s)*u-s := div_mul_cancel₀ _ r.ne'
  have pin (e : u=v) : p=w := by
    apply mul_right_cancel₀ r.ne'; rw [← e] at V; linear_combination -V-W
  have vi : 0<v ∧ v<1 := by
    constructor
    · exact div_pos (add_pos hs.1 (mul_pos r hp.1)) l
    · apply (div_lt_one l).mpr; nlinarith only [mul_nonneg r.le (sub_nonneg.mpr hp.2.le),hs.1]
  refine ⟨?_,?_,⟨And.left,fun e ↦ ⟨e,pin e⟩⟩⟩
  · constructor
    · intro h; simp only [panel,Prod.mk.injEq] at h; obtain ⟨a,b,c⟩ := h
      have nz : (u*(1-p)+(1-u)*p)*(1-s)≠0 :=
        (mul_pos (add_pos (mul_pos hu.1 (sub_pos.mpr hp.2)) (mul_pos (sub_pos.mpr hu.2)
          hp.1)) r).ne'
      rw [← b] at c; have eq : s=S := add_left_cancel (mul_right_cancel₀ nz c); subst S
      let z := (s+(1-s)*P)/(1+s); have Z : z*(1+s)=s+(1-s)*P := div_mul_cancel₀ _ l.ne'
      have sum : u+v=U+z := by apply mul_right_cancel₀ l.ne'; linear_combination 2*a+b+V-Z
      have prod : u*v=U*z := by apply mul_right_cancel₀ l.ne'; linear_combination a+u*V-U*Z
      have fac : (U-u)*(U-v)=0 := by linear_combination -U*sum+prod
      refine ⟨rfl,?_⟩; rcases mul_eq_zero.mp fac with e|e
      · left; have eq := sub_eq_zero.mp e; subst U; have vz : v=z := by linarith only [sum]
        exact ⟨rfl,by apply mul_left_cancel₀ r.ne'; rw [vz] at V; linear_combination Z-V⟩
      · right; have uv := sub_eq_zero.mp e; refine ⟨uv,?_⟩
        have uz : u=z := by rw [uv] at sum; linarith only [sum]
        apply mul_right_cancel₀ r.ne'; rw [← uz] at Z; linear_combination -Z-W
    · rintro ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · rfl
      · simp only [panel,Prod.mk.injEq]; dsimp only [v,w]; field_simp [l.ne',r.ne']; ring_nf; tauto
  · dsimp only [w]; rw [div_pos_iff_of_pos_right r,div_lt_one r]; constructor <;> grind

end MathlibExt.Probability.UnorderedBinaryEndpointAlias
