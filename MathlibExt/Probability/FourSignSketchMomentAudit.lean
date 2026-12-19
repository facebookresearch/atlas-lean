/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Even moment audit of four sign hashes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Definition 3.31, p. 72; §3.6, Problem 3.6, pp. 75–76. Vadhan asks for a frequency-moment
estimate based on four-wise independent signs. The converse audit of specified even correlations
is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.FourSignSketchMomentAudit
open Finset

/-- **Numerical value of a hash sign.** True represents plus one and false minus
one. A simultaneous polarity change reverses every counter but leaves its square intact.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Definition 3.31, p. 72; §3.6, Problem 3.6, pp. 75–76. Vadhan asks about counters updated
by hash signs. The sign convention is specified here. -/
def val (b : Bool) : ℤ := if b then 1 else -1

/-- **Audit of four-sign correlations by even sketch moments.** Fix any four sign
outputs on a finite weighted seed space of total mass one. For a pair, the expected
square of the two-sign sum equals two plus twice the pair correlation. For four signs
the fourth moment is forty plus thirty-two times the sum of their six pair correlations
plus twenty-four times the fourfold correlation. Consequently the six ideal pair tests
and the ideal fourfold sketch moment are equivalent to vanishing of all seven even
correlations. These tests impose no condition on odd correlations: flipping the global
polarity separately at each seed preserves every probed moment.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Definition 3.31, p. 72; §3.6, Problem 3.6, pp. 75–76. Vadhan asks for a frequency-moment
estimate using four-wise independent signs. This converse audit concerns the listed even
statistics only and is proved here. -/
theorem audit {S : Type*} [Fintype S] (p : S → ℝ) (s : S → Fin 4 → Bool) (sumP : ∑ z, p z = 1) :
    let E := fun f : S → ℝ ↦ ∑ z,p z*f z
    let v := fun z i ↦ (val (s z i):ℝ)
    let C := fun i j ↦ E fun z ↦ v z i*v z j
    let Q := E fun z ↦ v z 0*v z 1*v z 2*v z 3
    let pair := fun i j ↦ E fun z ↦ (v z i+v z j)^2
    let fourth := E fun z ↦ (v z 0+v z 1+v z 2+v z 3)^4
    (∀ i j,pair i j=2+2*C i j) ∧
      fourth=40+32*(C 0 1+C 0 2+C 0 3+C 1 2+C 1 3+C 2 3)+24*Q ∧
      (((∀ i j : Fin 4,i<j → pair i j=2) ∧ fourth=40) ↔
        (∀ i j : Fin 4,i<j → C i j=0) ∧ Q=0) ∧
      ∀ (b : S → Bool) z,let t := fun i ↦ if b z then -v z i else v z i
        (∀ i j,(t i+t j)^2=(v z i+v z j)^2) ∧
          (t 0+t 1+t 2+t 3)^4=(v z 0+v z 1+v z 2+v z 3)^4 := by
  intro E v C Q pair fourth
  have lin (a : ℝ) (f g : S → ℝ) : E (fun z ↦ a*f z+g z)=a*E f+E g := by
    dsimp [E]; simp_rw [mul_add,sum_add_distrib,mul_left_comm (p _) a _,← mul_sum]
  have ec (a : ℝ) : E (fun _ ↦ a)=a := by dsimp [E]; rw [← sum_mul,sumP,one_mul]
  have sum (f g : S → ℝ) : E (fun z ↦ f z+g z)=E f+E g := by simpa using lin 1 f g
  have scale (a : ℝ) (f : S → ℝ) : E (fun z ↦ a*f z)=a*E f := by
    simpa [ec] using lin a f (fun _ ↦ 0)
  have tw i j : pair i j=2+2*C i j := by
    have pt z : (v z i+v z j)^2=2+2*(v z i*v z j) := by
      cases h : s z i <;> cases k : s z j <;> norm_num [v,val,h,k]
    dsimp only [pair,C]; simp_rw [pt,sum,scale,ec]
  have fw : fourth=40+32*(C 0 1+C 0 2+C 0 3+C 1 2+C 1 3+C 2 3)+24*Q := by
    have algebra (a b c d : Bool) : (val a+val b+val c+val d)^4=
        40+32*(val a*val b+val a*val c+val a*val d+val b*val c+val b*val d+val c*val d)+
        24*(val a*val b*val c*val d) := by cases a <;> cases b <;> cases c <;> cases d <;> decide
    have pt z := algebra (s z 0) (s z 1) (s z 2) (s z 3)
    dsimp only [fourth,Q,C]; conv_lhs =>
      arg 1; ext z; rw [show (v z 0+v z 1+v z 2+v z 3)^4=
        40+32*(v z 0*v z 1+v z 0*v z 2+v z 0*v z 3+v z 1*v z 2+v z 1*v z 3+v z 2*v z 3)+
        24*(v z 0*v z 1*v z 2*v z 3) by dsimp only [v]; exact_mod_cast pt z]
    simp_rw [sum,scale,sum,ec]
  refine ⟨tw,fw,⟨?_,?_⟩,?_⟩
  · rintro ⟨h,m⟩; have zero (i j : Fin 4) (lt : i<j) : C i j=0 := by linarith [tw i j,h i j lt]
    refine ⟨zero,?_⟩; linarith [zero 0 1 (by decide),zero 0 2 (by decide),zero 0 3 (by decide),
      zero 1 2 (by decide),zero 1 3 (by decide),zero 2 3 (by decide)]
  · rintro ⟨zero,q⟩; refine ⟨fun i j lt ↦ by rw [tw,zero _ _ lt]; ring,?_⟩
    linarith [zero 0 1 (by decide),zero 0 2 (by decide),zero 0 3 (by decide),
      zero 1 2 (by decide),zero 1 3 (by decide),zero 2 3 (by decide)]
  · intro b z; dsimp only; cases b z with
    | false => simp
    | true => simp only [↓reduceIte]; constructor <;> intros <;> ring

end MathlibExt.Probability.FourSignSketchMomentAudit
