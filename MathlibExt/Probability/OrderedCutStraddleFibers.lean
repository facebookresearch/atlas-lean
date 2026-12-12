/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Ordered cut information from independent pairs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent draws, p. 24; §6.1.2, finite source masses, pp. 171–173. Vadhan uses
independent samples and finite source masses. The straddling test and exact location of the branch
ambiguity are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.OrderedCutStraddleFibers
open Finset

/-- **Chance of straddling an ordered cut.** When the lower side has probability
$x$, exactly one of two independent draws falls there with probability $2x(1-x)$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent draws, p. 24; §6.1.2, finite source masses, pp. 171–173. Vadhan considers
independent finite samples. This anonymous two-draw cut measurement is defined here. -/
def cross (x : ℝ) := 2*x*(1-x)

/-- **Only the highest folded plateau permits a cumulative branch choice.** Let a
nondecreasing cumulative profile on a finite ordered cut grid take values in $[0,1]$.
Fold each value $x$ to the smaller of $x$ and $1-x$. All monotone alternatives with the
same crossing probabilities agree off the cuts of maximum folded value. On those cuts
choose the lower or the upper branch, with the lower choices forming an initial segment
of the plateau. Every such ordered choice preserves all the readouts and monotonicity.
If the grid includes fixed outer boundaries their prescribed values must also be respected.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent draws, p. 24; §6.1.2, finite source masses, pp. 171–173. Vadhan uses
independent draws and finite source probabilities. This straddle ambiguity and its plateau
localization are proved here. -/
theorem plateau {I : Type*} [LinearOrder I] [Fintype I] [Nonempty I] (F : I → ℝ)
    (ord : Monotone F) :
    let w := fun i ↦ min (F i) (1-F i); let m := univ.sup' univ_nonempty w
    ∀ G : I → ℝ,(Monotone G ∧ ∀ i,cross (F i)=cross (G i)) ↔
      (∀ i,w i < m → G i=F i) ∧ (∀ i,w i=m → G i=m ∨ G i=1-m) ∧
      (∀ i j,i ≤ j → w i=m → w j=m → G i ≤ G j) := by
  classical
  intro w m G
  have small i : w i ≤ m := le_sup' w (mem_univ i)
  have lo i : w i ≤ F i := min_le_left ..
  have hi i : F i ≤ 1-w i := by have z : w i ≤ 1-F i := min_le_right ..; linarith
  have branches i : F i=w i ∨ F i=1-w i := by
    dsimp [w]; rcases le_total (F i) (1-F i) with e|e
    · rw [min_eq_left e]; exact Or.inl rfl
    · rw [min_eq_right e]; exact Or.inr (by ring)
  have equiv x y : cross x=cross y ↔ y=x ∨ y=1-x := by
    dsimp [cross]; constructor
    · intro e; have z : (y-x)*(y-(1-x))=0 := by linear_combination e/2
      rcases mul_eq_zero.mp z with h|h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (sub_eq_zero.mp h)
    · rintro (rfl|rfl) <;> ring
  obtain ⟨k,_,maxK⟩ := exists_mem_eq_sup' (s := (univ : Finset I)) univ_nonempty w
  have middle i (eq : w i=m) : m ≤ F i ∧ F i ≤ 1-m := by rw [← eq]; exact ⟨lo i,hi i⟩
  have before i j (lt : w i < m) (eq : w j=m) (le : i ≤ j) : F i=w i := by
    rcases branches i with e|e; · exact e
    have z := ord le; have b := (middle j eq).2; linarith only [e,lt,z,b]
  have after i j (lt : w j < m) (eq : w i=m) (le : i ≤ j) : F j=1-w j := by
    rcases branches j with e|e
    · have z := ord le; have a := (middle i eq).1; linarith only [e,lt,z,a]
    exact e
  constructor
  · rintro ⟨mon,obs⟩; have options i : G i=w i ∨ G i=1-w i := by
      rcases (equiv _ _).mp (obs i) with a|a <;> rcases branches i with e|e <;>
        first | left; linarith | right; linarith
    have mid : m ≤ G k ∧ G k ≤ 1-m := by
      have f := middle k maxK.symm; have z := (equiv _ _).mp (obs k)
      rcases z with h|h <;> constructor <;> linarith only [f.1,f.2,h]
    refine ⟨?_,fun i e ↦ e ▸ options i,fun i j ij _ _ ↦ mon ij⟩
    intro i lt; rcases le_total i k with le|le
    · rw [before i k lt maxK.symm le]; rcases options i with e|e; · exact e
      have z := mon le; linarith only [e,lt,z,mid.2]
    · rw [after k i lt maxK.symm le]; rcases options i with e|e
      · have z := mon le; linarith only [e,lt,z,mid.1]
      exact e
  · rintro ⟨off,on,ordered⟩; have half : m ≤ 1-m := by
      have z := middle k maxK.symm; linarith only [z.1,z.2]
    constructor
    · intro i j le; rcases (small i).lt_or_eq with a|a <;> rcases (small j).lt_or_eq with b|b
      · rw [off i a,off j b]; exact ord le
      · rw [off i a,before i j a b le]; rcases on j b with h|h <;> linarith only [h,a,half]
      · rw [off j b,after i j b a le]; rcases on i a with h|h <;> linarith only [h,b,half]
      · exact ordered i j le a b
    · intro i; apply (equiv _ _).mpr; rcases (small i).lt_or_eq with a|a
      · left; exact off i a
      · rcases on i a with h|h <;> rcases branches i with e|e <;>
        first | left; linarith | right; linarith

end MathlibExt.Probability.OrderedCutStraddleFibers
