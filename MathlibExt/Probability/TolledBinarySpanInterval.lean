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
# Endpoint tolls on binary statistical distances

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan defines statistical distance as an event-probability
discrepancy. The tolled pairwise observation and its attainable binary-law span interval are
derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.TolledBinarySpanInterval

/-- **A charged comparison of two Bernoulli laws.** Each law is specified by its
success probability. Its two-point statistical distance to another law is their
absolute difference. Each labelled terminal adds its own fixed nonnegative toll;
only pairs of different labels need to be read.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan defines statistical distance by testing events. This
observation adds terminal-dependent fees to a binary-law comparison. -/
def bill (x y c d : ℝ) := |x-y|+c+d

/-- **Tolled binary-law comparisons determine a sharp interval for the extreme span.**
Two named terminals enclose all the interior probabilities, with named inner witnesses
for the smallest and largest interior values. Read the terminal comparison, all
terminal-to-interior comparisons and all distinct interior pairs. Competing models
must still be bracketed by the two terminals, must use probabilities in the unit
interval, and may redistribute nonnegative fees. Every span between the interior
width and the smaller of one and the observed terminal bill is feasible, inclusive.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan treats statistical difference of finite laws. The complete
span interval with unobserved additive comparison tolls is derived here. -/
theorem spans {I : Type*} (a b : I) (x c : I → ℝ) (l r f g t : ℝ)
    (box : 0 ≤ l ∧ l ≤ x a ∧ x b ≤ r ∧ r ≤ 1) (order : ∀ i, x a ≤ x i ∧ x i ≤ x b)
    (fees : 0 ≤ f ∧ 0 ≤ g ∧ ∀ i, 0 ≤ c i) :
    let fit := fun L R F G (y C : I → ℝ) ↦ 0≤L ∧ R≤1 ∧ 0≤F ∧ 0≤G ∧
      (∀ i,L≤y i ∧ y i≤R ∧ 0≤C i) ∧ bill L R F G=bill l r f g ∧
      (∀ i,bill L (y i) F (C i)=bill l (x i) f (c i) ∧
        bill (y i) R (C i) G=bill (x i) r (c i) g) ∧
      ∀ i j,i≠j → bill (y i) (y j) (C i) (C j)=bill (x i) (x j) (c i) (c j)
    (∃ L R F G y C,fit L R F G y C ∧ R-L=t) ↔ x b-x a≤t ∧ t≤min 1 (bill l r f g) := by
  intro fit; obtain ⟨p,lx,xr,s⟩ := box; obtain ⟨pf,pg,pc⟩ := fees
  have left i := lx.trans (order i).1; have right i := (order i).2.trans xr
  have lr := (left a).trans (right a)
  have posBill u v f g (h : u≤v) : bill u v f g=v-u+f+g := by
    rw [bill,abs_of_nonpos (sub_nonpos.mpr h)]; ring
  constructor
  · rintro ⟨L,R,F,G,y,C,⟨pL,lR,pF,pG,bounds,outer,probes,_⟩,eq⟩
    have LR := (bounds a).1.trans (bounds a).2.1
    rw [posBill _ _ _ _ LR] at outer
    refine ⟨?_,le_min (by linarith) (by linarith only [eq,outer,pF,pG])⟩
    have delta i : 2*y i-L-R+F-G=2*x i-l-r+f-g := by
      obtain ⟨u,v⟩ := probes i; rw [posBill _ _ _ _ (bounds i).1,posBill _ _ _ _ (left i)] at u
      rw [posBill _ _ _ _ (bounds i).2.1,posBill _ _ _ _ (right i)] at v; linarith
    linarith only [delta a,delta b,(bounds a).1,(bounds b).2.1,eq]
  · rintro ⟨width,cap⟩; obtain ⟨top,charge⟩ := le_min_iff.mp cap
    rw [posBill _ _ _ _ lr] at charge
    let spare := t-(x b-x a); let room := x a-l+f; let L := x a-min room spare
    let R := L+t
    have s0 : 0≤spare := by dsimp [spare]; linarith
    have r0 : 0≤room := by dsimp [room]; linarith
    have low : l-f≤L ∧ L≤x a := by dsimp [L,room]; constructor <;> grind
    have high : x b≤R ∧ R≤r+g := by dsimp [R,L,spare,room]; constructor <;> grind
    let y := fun i ↦ x i-L
    refine ⟨0,t,L-l+f,r-R+g,y,c,?_,by ring⟩
    refine ⟨le_rfl,top,by linarith,by linarith,fun i ↦ ?_,?_,?_,?_⟩
    · dsimp [y]; have h := order i; dsimp only [R] at high; exact ⟨by linarith,by linarith,pc i⟩
    · rw [posBill _ _ _ _ (show 0≤t by linarith [(order a).2]),posBill _ _ _ _ lr]; dsimp [R]; ring
    · intro i; have h := order i; dsimp only [y,R] at *
      rw [posBill _ _ _ _ (show 0≤x i-L by linarith),posBill _ _ _ _ (left i),
        posBill _ _ _ _ (show x i-L≤t by linarith),posBill _ _ _ _ (right i)]; constructor <;> ring
    · intro i j _; simp only [bill,y,sub_sub_sub_cancel_right]

end MathlibExt.Probability.TolledBinarySpanInterval
