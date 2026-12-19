/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic

/-!
# Alternating directory spill with static readout offsets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static address hashing, p. 67. Vadhan describes a static bucket table. The
opposite-direction spill readouts and their calibration obstruction are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.AlternatingSpillPedestalClock

/-- **One directional spill step on a directory permutation.** Fraction $a$ is
transported from the indicated neighbor; the rest remains. The opposite step
uses the inverse permutation. The measured bin level can have a fixed additive
pedestal, so changes rather than absolute loads are used in calibration.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static address hashing, p. 67. Vadhan places keys into buckets of a static table. The
opposite-direction spill model is defined here. -/
def spill {I : Type*} (s : I ≃ I) (a : ℝ) (x : I → ℝ) (i : I) := (1-a)*x i+a*x (s i)

/-- **Three successive load changes under forward, backward and forward spill.**
A common pedestal at each named bin drops out of all three differences. The two
forward steps use the same rate; the backward rate is not assumed equal to it.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static address hashing, p. 67. Vadhan describes hash-table addresses. This three-pass
differential readout is defined here. -/
def changes {I : Type*} (s : I ≃ I) (a b : ℝ) (x : I → ℝ) (i : I) :=
  let y := spill s a x; let z := spill s.symm b y
  (y i-x i,z i-y i,spill s a z i-z i)

private theorem equations {I : Type*} (s : I ≃ I) (a b : ℝ) (x : I → ℝ) (pa : a ≠ 0) (i : I) :
    let d := fun k ↦ (changes s a b x k).1; let e := fun k ↦ (changes s a b x k).2.1
    e i= -b*d i-(b*(1-a)/a)*d (s.symm i) ∧
      (changes s a b x i).2.2=d i+a*(d (s i)-d i+e (s i)-e i) := by
  dsimp [changes,spill]; simp only [Equiv.apply_symm_apply,Equiv.symm_apply_apply]; constructor
  · field_simp; ring
  · ring

/-- **Complementary calibration tests include checkerboard data and the half-spill failure.**
The reference and candidate rates are interior. If two first-change rows and their
backward shifts have nonzero determinant, the changes identify both rates. Even
when the first changes alternate sign, three passes suffice provided a bin changes
and the first rate is not one half. At half-spill a positive alternating two-bin
load gives identical changes for every backward rate. In the identifiable cases
the hidden starting loads need not agree: only their neighbor differences must.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static address hashing, p. 67. Vadhan uses a table indexed by hash addresses. The
alternating-spill identification tests and the loss of the backward rate at half-spill are
derived here. -/
theorem calibrate {I : Type*} (s : I ≃ I) (a b A B : ℝ) (x y : I → ℝ) (i j : I)
    (rates : a ∈ Set.Ioo (0 : ℝ) 1 ∧ b ∈ Set.Ioo (0 : ℝ) 1)
    (alt : A ∈ Set.Ioo (0 : ℝ) 1 ∧ B ∈ Set.Ioo (0 : ℝ) 1) :
    let d := fun k ↦ (changes s a b x k).1
    ((d i*d (s.symm j)≠d j*d (s.symm i) ∨
        (d i≠0 ∧ (∀ k,d (s k)= -d k) ∧ 2*a≠1)) →
      ((∀ k,changes s a b x k=changes s A B y k) ↔ a=A ∧ b=B ∧
        ∀ k,x (s k)-x k=y (s k)-y k)) ∧
      (let flip : Bool ≃ Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩
       let w := fun z : Bool ↦ if z then (3:ℝ) else 1
       ∀ u v k,changes flip (1/2) u w k=changes flip (1/2) v w k) := by
  classical
  intro d; constructor
  · intro data; constructor
    · intro obs; let e := fun k ↦ (changes s a b x k).2.1
      let v := b*(1-a)/a; let V := B*(1-A)/A
      have eq k : e k= -b*d k-v*d (s.symm k) := (equations s a b x rates.1.1.ne' k).1
      have other k : e k= -B*d k-V*d (s.symm k) := by
        dsimp only [e,d,V]; simp only [obs]; exact (equations s A B y alt.1.1.ne' k).1
      have f k : (a-A)*(d (s k)-d k+e (s k)-e k)=0 := by
        have g := (equations s a b x rates.1.1.ne' k).2
        have h := (equations s A B y alt.1.1.ne' k).2; simp only [←obs] at h
        dsimp only [d,e]; linear_combination h-g
      have solve : a=A ∧ b=B := by
        rcases data with det|⟨nz,alts,nh⟩
        · have u k : (b-B)*d k+(v-V)*d (s.symm k)=0 := by linear_combination eq k-other k
          have z : (b-B)*(d i*d (s.symm j)-d j*d (s.symm i))=0 := by
            linear_combination d (s.symm j)*u i-d (s.symm i)*u j
          have be := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr det))
          have z' : (v-V)*(d i*d (s.symm j)-d j*d (s.symm i))=0 := by
            linear_combination d i*u j-d j*u i
          have vv := sub_eq_zero.mp ((mul_eq_zero.mp z').resolve_right (sub_ne_zero.mpr det))
          dsimp only [v,V] at vv; rw [be] at vv; field_simp [rates.1.1.ne',alt.1.1.ne'] at vv
          refine ⟨?_,be⟩; apply mul_left_cancel₀ alt.2.1.ne'; linear_combination -vv
        · have pred k : d (s.symm k)= -d k := by
            have z := alts (s.symm k); simpa using congrArg Neg.neg z.symm
          have E k : e k=(v-b)*d k := by rw [eq,pred]; ring
          have av : a*v=b*(1-a) := by dsimp only [v]; field_simp [rates.1.1.ne']
          have non : 1+v-b≠0 := by
            intro z; have h := mul_pos rates.1.1 (sub_pos.mpr rates.2.2)
            have g := mul_pos rates.2.1 (sub_pos.mpr rates.1.2)
            nlinarith only [av,h,g,congrArg (a*·) z]
          have co : d (s i)-d i+e (s i)-e i≠0 := by
            rw [E,E,alts]; intro z; apply (mul_ne_zero non nz); linear_combination -z/2
          have ae := sub_eq_zero.mp ((mul_eq_zero.mp (f i)).resolve_right co)
          have r := (eq i).symm.trans (other i); rw [pred] at r
          have br : (v-b)=(V-B) := by apply mul_right_cancel₀ nz; linear_combination r
          dsimp only [v,V] at br; rw [←ae] at br; field_simp [rates.1.1.ne'] at br
          refine ⟨ae,?_⟩; apply mul_right_cancel₀ (sub_ne_zero.mpr nh); linear_combination -br
      obtain ⟨rfl,rfl⟩ := solve; refine ⟨rfl,rfl,?_⟩; intro k
      have u := congrArg Prod.fst (obs k); dsimp [changes,spill] at u
      apply mul_left_cancel₀ rates.1.1.ne'; linear_combination u
    · rintro ⟨rfl,rfl,eq⟩ k
      dsimp [changes,spill]; simp only [Equiv.apply_symm_apply,Equiv.symm_apply_apply]
      have pre := eq (s.symm k); simp only [Equiv.apply_symm_apply] at pre
      apply Prod.ext
      · linear_combination a*eq k
      · apply Prod.ext
        · linear_combination -b*(1-a)*pre-a*b*eq k
        · linear_combination a*((1-a)*(1-b)+a*b)*eq k+a^2*(1-b)*eq (s k)+a*b*(1-a)*pre
  · intro flip w u v k; cases k <;> norm_num [changes,spill,flip,w] <;> constructor <;> ring

end MathlibExt.Combinatorics.AlternatingSpillPedestalClock
