/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset

/-- **Four consecutive alarms reveal a sharp direction gap, attained only by a six-tick clock.**
A stationary binary alarm register has four-bit word masses $p$ (bits read oldest first).
Nonnegative masses sum to one, and every three-bit prefix and suffix have the same law.
The excess of 1101 over its reverse 1011 vanishes exactly when all four-bit word
probabilities equal those of their reverses. Its sharp range is $[-1/6,1/6]$: either
endpoint forces the uniform window law of the repeating word 001101 or its reversal.
Under independent readings with false-alarm chance $f$ and hit chance $f+g$, the signed
excess is multiplied by $g^3$, including a sign change if reported bits are anticorrelated.
The noisy excess below subtracts the probabilities of the two reported words by factoring
out their first and last hits. No assumption of Markov dependence is required.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, provides independent finite choices for the
readout. The direction certificate, equality cases and noisy bound are local. -/
theorem four_alarm_direction_bound (p : ℕ → ℝ) (pos : ∀ i < 16, 0 ≤ p i)
    (mass : ∑ i ∈ range 16, p i = 1)
    (flow : ∀ j < 8, p (2 * j) + p (2 * j + 1) = p j + p (j + 8))
    (f g : ℝ) (falseAlarm : f ∈ Set.Icc (0 : ℝ) 1) (hit : f + g ∈ Set.Icc (0 : ℝ) 1) :
    let J := p 13-p 11
    let bit := fun n i : ℕ => if n.testBit i then (1:ℝ) else 0
    let rev := fun n : ℕ => (n%2)*8+((n/2)%2)*4+((n/4)%2)*2+((n/8)%2)
    let read := fun n i => f+g*bit n i
    let Q := ∑ n∈range 16,p n*read n 3*read n 0*(read n 2-read n 1)
    let top : Finset ℕ := {3,4,6,9,10,13}
    (J=0 ↔ ∀ i<16,p i=p (rev i)) ∧ J∈Set.Icc (-(1/6:ℝ)) (1/6) ∧
      (J=1/6 ↔ ∀ i<16,p i=if i∈top then 1/6 else 0) ∧
      (J= -(1/6) ↔ ∀ i<16,p i=if rev i∈top then 1/6 else 0) ∧
      Q=g^3*J ∧ (g≠0 → (Q=0 ↔ ∀ i<16,p i=p (rev i))) ∧
      |Q|≤|g|^3/6 ∧ |g|≤1 := by
  intro J bit rev read Q top
  have h0 := flow 0 (by decide); norm_num at h0
  have h1 := flow 1 (by decide); norm_num at h1
  have h2 := flow 2 (by decide); norm_num at h2
  have h3 := flow 3 (by decide); norm_num at h3
  have h4 := flow 4 (by decide); norm_num at h4
  have h5 := flow 5 (by decide); norm_num at h5
  have h6 := flow 6 (by decide); norm_num at h6
  have h7 := flow 7 (by decide); norm_num at h7
  have p0 := pos 0 (by decide)
  have p1 := pos 1 (by decide)
  have p2 := pos 2 (by decide)
  have p3 := pos 3 (by decide)
  have p4 := pos 4 (by decide)
  have p5 := pos 5 (by decide)
  have p6 := pos 6 (by decide)
  have p7 := pos 7 (by decide)
  have p8 := pos 8 (by decide)
  have p9 := pos 9 (by decide)
  have p10 := pos 10 (by decide)
  have p11 := pos 11 (by decide)
  have p12 := pos 12 (by decide)
  have p13 := pos 13 (by decide)
  have p14 := pos 14 (by decide)
  have p15 := pos 15 (by decide)
  norm_num [sum_range_succ] at mass
  have sym : J=0 ↔ ∀ i<16,p i=p (rev i) := by
    constructor
    · intro z i hi; dsimp only [J] at z; interval_cases i <;> norm_num [rev] <;> linarith
    · intro eq; have e := eq 13 (by decide); norm_num [rev] at e; exact sub_eq_zero.mpr e
  let s0 := 2*p 0+1*p 1+6*p 2+4*p 5
      +1*p 7+1*p 8+6*p 11+8*p 12
      +1*p 14+2*p 15
  have id0 : s0=2-12*J := by
    dsimp only [s0,J]; linarith only [mass,h1,h2,h3,h4,h5,h6,h0,h7]
  have n0 : 0≤s0 := by dsimp only [s0]; positivity
  have eq0 : J=1/6 ↔ ∀ i<16,p i=if i∈top then 1/6 else 0 := by
    constructor
    · intro z; have zero : s0=0 := by linarith only [id0,z]
      dsimp only [s0] at zero
      have z0 : p 0=0 := by linarith only [zero,p0,p1,p2,p5,p7,p8,p11,p12,p14,p15]
      have z1 : p 1=0 := by linarith only [zero,p0,p1,p2,p5,p7,p8,p11,p12,p14,p15]
      have z2 : p 2=0 := by linarith only [zero,p0,p1,p2,p5,p7,p8,p11,p12,p14,p15]
      have z5 : p 5=0 := by linarith only [zero,p0,p1,p2,p5,p7,p8,p11,p12,p14,p15]
      have z7 : p 7=0 := by linarith only [zero,p0,p1,p2,p5,p7,p8,p11,p12,p14,p15]
      have z8 : p 8=0 := by linarith only [zero,p0,p1,p2,p5,p7,p8,p11,p12,p14,p15]
      have z11 : p 11=0 := by linarith only [zero,p0,p1,p2,p5,p7,p8,p11,p12,p14,p15]
      have z12 : p 12=0 := by linarith only [zero,p0,p1,p2,p5,p7,p8,p11,p12,p14,p15]
      have z14 : p 14=0 := by linarith only [zero,p0,p1,p2,p5,p7,p8,p11,p12,p14,p15]
      have z15 : p 15=0 := by linarith only [zero,p0,p1,p2,p5,p7,p8,p11,p12,p14,p15]
      intro i hi; interval_cases i <;> norm_num [top,rev] <;> linarith only [mass,h0,h1,h2,h3,
        h4,h5,h6,h7,z0,z1,z2,z5,z7,z8,z11,z12,z14,z15]
    · intro eq; have a := eq 13 (by decide); have b := eq 11 (by decide)
      norm_num [rev,top] at a b; dsimp only [J]; linarith only [a,b]
  let s1 := 2*p 0+1*p 8+6*p 4+4*p 10
      +1*p 14+1*p 1+6*p 13+8*p 3
      +1*p 7+2*p 15
  have id1 : s1=2+12*J := by
    dsimp only [s1,J]; linarith only [mass,h1,h2,h3,h4,h5,h6,h0,h7]
  have n1 : 0≤s1 := by dsimp only [s1]; positivity
  have eq1 : J=-(1/6) ↔ ∀ i<16,p i=if rev i∈top then 1/6 else 0 := by
    constructor
    · intro z; have zero : s1=0 := by linarith only [id1,z]
      dsimp only [s1] at zero
      have z0 : p 0=0 := by linarith only [zero,p0,p8,p4,p10,p14,p1,p13,p3,p7,p15]
      have z8 : p 8=0 := by linarith only [zero,p0,p8,p4,p10,p14,p1,p13,p3,p7,p15]
      have z4 : p 4=0 := by linarith only [zero,p0,p8,p4,p10,p14,p1,p13,p3,p7,p15]
      have z10 : p 10=0 := by linarith only [zero,p0,p8,p4,p10,p14,p1,p13,p3,p7,p15]
      have z14 : p 14=0 := by linarith only [zero,p0,p8,p4,p10,p14,p1,p13,p3,p7,p15]
      have z1 : p 1=0 := by linarith only [zero,p0,p8,p4,p10,p14,p1,p13,p3,p7,p15]
      have z13 : p 13=0 := by linarith only [zero,p0,p8,p4,p10,p14,p1,p13,p3,p7,p15]
      have z3 : p 3=0 := by linarith only [zero,p0,p8,p4,p10,p14,p1,p13,p3,p7,p15]
      have z7 : p 7=0 := by linarith only [zero,p0,p8,p4,p10,p14,p1,p13,p3,p7,p15]
      have z15 : p 15=0 := by linarith only [zero,p0,p8,p4,p10,p14,p1,p13,p3,p7,p15]
      intro i hi; interval_cases i <;> norm_num [top,rev] <;> linarith only [mass,h0,h1,h2,h3,
        h4,h5,h6,h7,z0,z8,z4,z10,z14,z1,z13,z3,z7,z15]
    · intro eq; have a := eq 13 (by decide); have b := eq 11 (by decide)
      norm_num [rev,top] at a b; dsimp only [J]; linarith only [a,b]
  have linear : Q=g^3*J := by
    dsimp only [Q,read,bit,J]; norm_num [Finset.sum_range_succ,Nat.testBit]
    linear_combination (-1*g*f^2+-1*g^2*f)*h0
      +(-1*g*f^2+-1*g^2*f)*h1
      +(0*g*f^2+-1*g^2*f)*h2
      +(-1*g*f^2+-1*g^2*f)*h4
      +(-1*g*f^2+-2*g^2*f)*h5
  have lo : -(1/6:ℝ)≤J := by linarith only [id1,n1]
  have hi : J≤1/6 := by linarith only [id0,n0]
  refine ⟨sym,⟨lo,hi⟩,eq0,eq1,linear,?_,?_,?_⟩
  · intro nz; rw [linear,mul_eq_zero]; simpa only [pow_ne_zero _ nz,false_or] using sym
  · rw [linear,abs_mul,abs_pow]; calc
      |g|^3*|J| ≤ |g|^3*(1/6) := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨lo,hi⟩) (by positivity)
      _ = _ := by ring
  · apply abs_le.mpr; constructor <;> linarith only [falseAlarm.1,falseAlarm.2,hit.1,hit.2]

end MathlibExt.Probability
