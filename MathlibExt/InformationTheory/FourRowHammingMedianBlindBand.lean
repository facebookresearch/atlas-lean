/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Median mismatch hidden from all three-row histograms

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan counts the fraction of unequal word symbols. Here column
inventories are weighted and mismatch counts are optimized independently at each site.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.FourRowHammingMedianBlindBand
open Finset

private abbrev Hist := Bool → Bool → Bool → Bool → ℝ
private noncomputable def bit (b : Bool) (x : ℝ) := if b then x else 0
private noncomputable def fee (a b c d : ℝ) (i j k l : Bool) :=
  let on := bit i a+bit j b+bit k c+bit l d
  min on (a+b+c+d-on)
private noncomputable def sign (i : Bool) : ℝ := if i then -1 else 1

/-- **Least weighted sum of four Hamming mismatch counts over a common binary word.**
For four aligned binary rows, the histogram gives the mass of each of the
sixteen column types. For nonnegative row prices and column masses, the cheaper
of writing zero and writing one at that site gives the contribution below.
Counts divided by common word length instead give normalized Hamming loss.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan measures word errors by Hamming distance. The prices and the
loss of a common reconstruction for four words are introduced here. -/
noncomputable def loss (a b c d : ℝ) (F : Bool → Bool → Bool → Bool → ℝ) :=
  ∑ i,∑ j,∑ k,∑ l,F i j k l*(let on := (if i then a else 0)+(if j then b else 0)+(if k then c
      else 0)+(if l then d else 0)
  min on (a+b+c+d-on))

private def same (F G : Hist) := ∀ i j k,
  ((∑ l,F l i j k)=∑ l,G l i j k) ∧
  ((∑ l,F i l j k)=∑ l,G i l j k) ∧
  ((∑ l,F i j l k)=∑ l,G i j l k) ∧ ((∑ l,F i j k l)=∑ l,G i j k l)

private theorem parity (F G : Hist) (h : same F G) (i j k l : Bool) :
    F i j k l-G i j k l=(F false false false false-G false false false false)*
      sign i*sign j*sign k*sign l := by
  have flip (f g : Bool → ℝ) (s : (∑ i,f i)=∑ i,g i) (b : Bool) :
      f b-g b=(f false-g false)*sign b := by
    rw [Fintype.sum_bool,Fintype.sum_bool] at s; cases b <;> dsimp [sign] <;> linarith only [s]
  have a := flip (fun t ↦ F t j k l) (fun t ↦ G t j k l) (h j k l).1 i
  have b := flip (fun t ↦ F false t k l) (fun t ↦ G false t k l) (h false k l).2.1 j
  have c := flip (fun t ↦ F false false t l) (fun t ↦ G false false t l) (h false false l).2.2.1 k
  have d := flip (fun t ↦ F false false false t) (fun t ↦ G false false false t) (h false false
      false).2.2.2 l
  rw [a,b,c,d]; ring

/-- **Three-row histograms leave a two-band uncertainty in the four-row median.**
Use two nonnegative four-bit column histograms whose four named three-row
marginals agree, and four nonnegative prices in decreasing order. Multiply the
difference at the all-zero column by twice the smaller of twice the lightest
price and the positive part of the other three prices less the heaviest. This
is exactly the change in optimal total mismatch. In particular a dominant
heaviest row removes the uncertainty. The even- and odd-parity inventories
realize a unit all-zero difference with identical three-row marginals, so the
coefficient cannot be reduced, including when it vanishes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan counts differing symbols to quantify word errors. Here only
three-row histograms are available for assessing a four-row weighted reconstruction. -/
theorem band (a b c d : ℝ) (order : 0 ≤ d ∧ d ≤ c ∧ c ≤ b ∧ b ≤ a) :
    let matched := fun F G : Bool → Bool → Bool → Bool → ℝ ↦ ∀ i j k,
      ((∑ l,F l i j k)=∑ l,G l i j k) ∧ ((∑ l,F i l j k)=∑ l,G i l j k) ∧
      ((∑ l,F i j l k)=∑ l,G i j l k) ∧ ((∑ l,F i j k l)=∑ l,G i j k l)
    let width := 2*min (2*d) (max 0 (b+c+d-a))
    (∀ F G, (∀ i j k l,0≤F i j k l ∧ 0≤G i j k l) → matched F G →
      loss a b c d F-loss a b c d G=(F false false false false-G false false false false)*width) ∧
    ∃ F G, (∀ i j k l,F i j k l∈Set.Icc (0:ℝ) 1 ∧ G i j k l∈Set.Icc (0:ℝ) 1) ∧
      matched F G ∧ F false false false false-G false false false false=1 ∧
      loss a b c d F-loss a b c d G=width := by
  intro matched width
  have coeff : (∑ i,∑ j,∑ k,∑ l,sign i*sign j*sign k*sign l*fee a b c d i j k l)=width := by
    obtain ⟨d0,dc,cb,ba⟩ := order
    have v0 : fee a b c d false false false false=min (0) (a+b+c+d) := by
      dsimp [fee,bit]; congr 1 <;> ring
    have v1 : fee a b c d false false false true=min (d) (a+b+c) := by
      dsimp [fee,bit]; congr 1 <;> ring
    have v2 : fee a b c d false false true false=min (c) (a+b+d) := by
      dsimp [fee,bit]; congr 1 <;> ring
    have v3 : fee a b c d false false true true=min (c+d) (a+b) := by
      dsimp [fee,bit]; congr 1 <;> ring
    have v4 : fee a b c d false true false false=min (b) (a+c+d) := by
      dsimp [fee,bit]; congr 1 <;> ring
    have v5 : fee a b c d false true false true=min (b+d) (a+c) := by
      dsimp [fee,bit]; congr 1 <;> ring
    have v6 : fee a b c d false true true false=min (b+c) (a+d) := by
      dsimp [fee,bit]; congr 1 <;> ring
    have v7 : fee a b c d false true true true=min (b+c+d) (a) := by
      dsimp [fee,bit]; congr 1 <;> ring
    have v8 : fee a b c d true false false false=min (b+c+d) (a) := by
      dsimp [fee,bit]; rw [min_comm]; congr 1 <;> ring
    have v9 : fee a b c d true false false true=min (b+c) (a+d) := by
      dsimp [fee,bit]; rw [min_comm]; congr 1 <;> ring
    have v10 : fee a b c d true false true false=min (b+d) (a+c) := by
      dsimp [fee,bit]; rw [min_comm]; congr 1 <;> ring
    have v11 : fee a b c d true false true true=min (b) (a+c+d) := by
      dsimp [fee,bit]; rw [min_comm]; congr 1 <;> ring
    have v12 : fee a b c d true true false false=min (c+d) (a+b) := by
      dsimp [fee,bit]; rw [min_comm]; congr 1 <;> ring
    have v13 : fee a b c d true true false true=min (c) (a+b+d) := by
      dsimp [fee,bit]; rw [min_comm]; congr 1 <;> ring
    have v14 : fee a b c d true true true false=min (d) (a+b+c) := by
      dsimp [fee,bit]; rw [min_comm]; congr 1 <;> ring
    have v15 : fee a b c d true true true true=min (0) (a+b+c+d) := by
      dsimp [fee,bit]; rw [min_comm]; congr 1; ring
    simp only [Fintype.sum_bool,sign,ite_true,Bool.false_eq_true,ite_false,
      v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15]
    have basics : min 0 (a+b+c+d)=0 ∧ min d (a+b+c)=d ∧ min c (a+b+d)=c ∧
        min (c+d) (a+b)=c+d ∧ min b (a+c+d)=b ∧ min (b+d) (a+c)=b+d := by
      repeat' apply And.intro
      all_goals apply min_eq_left; linarith
    obtain ⟨h0,h1,h2,h3,h4,h5⟩ := basics
    rw [h0,h1,h2,h3,h4,h5]; dsimp only [width]
    by_cases heavy : b+c+d≤a
    · rw [min_eq_left heavy,max_eq_left (by linarith : b+c+d-a≤0),min_eq_right (by linarith :
        0≤2*d),min_eq_left (by linarith : b+c≤a+d)]
      ring
    · rw [min_eq_right (le_of_not_ge heavy),max_eq_right (by linarith : 0≤b+c+d-a)]
      by_cases band : b+c≤a+d
      · rw [min_eq_left band,min_eq_right (by linarith : b+c+d-a≤2*d)]; ring
      · rw [min_eq_right (le_of_not_ge band),min_eq_left (by linarith : 2*d≤b+c+d-a)]; ring
  have outcome (F G : Hist) (h : matched F G) : loss a b c d F-loss a b c d G=
      (F false false false false-G false false false false)*width := by
    change (∑ i,∑ j,∑ k,∑ l,F i j k l*fee a b c d i j k l)-(∑ i,∑ j,∑ k,∑ l,G i j k l*fee a b c
        d i j k l)=_
    rw [←coeff]
    simp only [←sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl; intro k _; apply sum_congr rfl; intro l _
    rw [←sub_mul,parity F G h]; ring
  refine ⟨fun F G _ h ↦ outcome F G h,?_⟩
  let F : Hist := fun i j k l ↦ if ((i ^^ j) ^^ (k ^^ l)) then 0 else 1
  let G : Hist := fun i j k l ↦ 1-F i j k l
  have obs : matched F G := by
    intro i j k; cases i <;> cases j <;> cases k <;> norm_num [F,G,Fintype.sum_bool]
  refine ⟨F,G,?_,obs,by norm_num [F,G],?_⟩
  · intro i j k l; dsimp only [F,G]; split <;> norm_num
  · rw [outcome F G obs]; norm_num [F,G]

end MathlibExt.InformationTheory.FourRowHammingMedianBlindBand
