/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Transposition bills with hidden site prices

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance as a fraction of differing
sites. The priced transposition experiment and its remaining ambiguity are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.PricedSwapWordGauge
open Finset

/-- **Weighted disagreement bill and the change from a pair transposition.** The
reference is $r$, the hidden word $s$. Use signed site prices $a_i$: positive when
the reference bit is false, negative when it is true. Then $a_i(s_i-r_i)$ charges
exactly the positive price on a mismatch and zero on a match. The second component
is the swapped bill minus the original, using the same reference and prices.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance as a fraction of differing
sites. The weighted baseline and transposition differences are defined here. -/
def readings {I : Type*} [Fintype I] (r s : I → Bool) (a : I → ℝ) (i j : I) :=
  let v := fun z : Bool ↦ if z then (1:ℝ) else 0
  (∑ k,a k*(v (s k)-v (r k)),(v (s j)-v (s i))*(a i-a j))

/-- **Transposition bills identify the word and allow only one signed price offset.**
On finitely many sites, require both bit values in the reference and in the reference model's
hidden word. In each candidate assume the correct strict price signs and distinct signed prices
on opposite hidden-bit classes. Every transposition is observed with its baseline. The hidden
words agree, and all signed prices differ by one constant. A nonzero constant is possible only
when the hidden and reference words have the same number of ones. Only candidate prices
satisfying the original sign constraints are compared.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan's relative distance is the fraction of disagreeing
coordinates. Recovery with unknown prices from exchanges against a fixed mixed reference is
derived here. -/
theorem fibers {I : Type*} [Fintype I] (r s q : I → Bool) (a b : I → ℝ) (i j u v : I)
    (source : s i = false ∧ s j = true) (ref : r u = false ∧ r v = true)
    (signs : ∀ k, if r k then a k < 0 ∧ b k < 0 else 0 < a k ∧ 0 < b k)
    (separate : ∀ k l, (s k ≠ s l → a k ≠ a l) ∧ (q k ≠ q l → b k ≠ b l)) :
    let bit := fun z : Bool ↦ if z then (1:ℝ) else 0
    (∀ k l,readings r s a k l=readings r q b k l) ↔ s=q ∧ ∃ c : ℝ,
      (∀ k,b k=a k+c) ∧ c*(∑ k,(bit (s k)-bit (r k)))=0 := by
  intro bit
  have base (c : ℝ) (h : ∀ k,b k=a k+c) :
      (∑ k,b k*(bit (s k)-bit (r k)))-(∑ k,a k*(bit (s k)-bit (r k)))=
      c*(∑ k,(bit (s k)-bit (r k))) := by
    rw [←sum_sub_distrib,mul_sum]; apply sum_congr rfl; intro k _; rw [h]; ring
  constructor
  · intro obs
    have delta k l : (bit (s l)-bit (s k))*(a k-a l)=(bit (q l)-bit (q k))*(b k-b l) :=
      congrArg Prod.snd (obs k l)
    have inj : Function.Injective bit := by
      intro x y; cases x <;> cases y <;> norm_num [bit]
    have zero (x y : Bool) (A B : ℝ) (sep : x≠y → A≠B) :
        (bit y-bit x)*(A-B)=0 ↔ x=y := by
      constructor
      · intro e; by_contra ne
        exact mul_ne_zero (sub_ne_zero.mpr (fun eq ↦ ne (inj eq.symm))) (sub_ne_zero.mpr (sep ne)) e
      · rintro rfl; ring
    have agree k l : s k=s l ↔ q k=q l := by
      rw [←zero _ _ _ _ (separate k l).1,delta,zero _ _ _ _ (separate k l).2]
    have join (w : I → ℝ) (h : ∀ k l,s k≠s l → w k=w l) : ∀ k,w k=w i := by
      have ne : s i≠s j := by simp [source]
      intro k; by_cases z : s k=s i
      · exact (h k j (z ▸ ne)).trans (h i j ne).symm
      · exact h k i z
    have same : s=q := by
      by_cases e : s i=q i
      · have align : ∀ x y t : Bool,(x=t ↔ y=t) → x=y := by decide
        funext k; apply align _ _ (s i); simpa only [←e] using agree k i
      · have flip : ∀ x y t u : Bool,t≠u → (x=t ↔ y=u) → y= !x := by decide
        have opposite k := flip _ _ _ _ e (agree k i)
        have negBit (x : Bool) : bit (!x)=1-bit x := by cases x <;> norm_num [bit]
        have all := join (fun k ↦ a k+b k) (by
          intro k l ne; have z := delta k l; rw [opposite k,opposite l,negBit,negBit] at z
          have nz : bit (s l)-bit (s k)≠0 := sub_ne_zero.mpr (fun eq ↦ ne (inj eq.symm))
          apply mul_left_cancel₀ nz
          linear_combination z)
        have pos := signs u; have neg := signs v; rw [ref.1] at pos; rw [ref.2] at neg
        simp only [Bool.false_eq_true,↓reduceIte] at pos neg
        have z := (all u).trans (all v).symm; exfalso; linarith
    subst q
    have all := join (fun k ↦ b k-a k) (by
      intro k l ne; have z := delta k l
      have eq := mul_left_cancel₀ (sub_ne_zero.mpr (fun eq ↦ ne (inj eq.symm))) z
      linarith only [eq])
    let c := b i-a i; have h k : b k=a k+c := by have z := all k; dsimp [c]; linarith
    have val := congrArg Prod.fst (obs i i)
    change (∑ k,a k*(bit (s k)-bit (r k)))=∑ k,b k*(bit (s k)-bit (r k)) at val
    exact ⟨rfl,c,h,by rw [←base c h,←val,sub_self]⟩
  · rintro ⟨rfl,c,h,z⟩ k l; apply Prod.ext
    · have t := base c h; rw [z] at t; exact (sub_eq_zero.mp t).symm
    · dsimp only [readings]; rw [h k,h l]; ring

end MathlibExt.InformationTheory.PricedSwapWordGauge
