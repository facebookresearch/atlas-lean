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
# Leave-one-out readouts of a vetoed oracle menu

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan studies oracle sampling for mean estimation. The
named probe-veto game and its inverse audit are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.VetoAuditPayoffReconstruction
open Finset

/-- **Interior value of a single-probe menu subject to a named veto.** A randomized
probe pays $w_i$ when label $i$ is chosen and not vetoed. In a menu of $n$ active
labels the value is $(n-1)/\sum_i(1/w_i)$. Outside the active regime this expression
is not asserted to be the value of the game.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan asks for oracle sampling of a mean. The
probe-payoff and precommitted-veto design is defined here. -/
noncomputable def value {I : Type*} (S : Finset I) (w : I → ℝ) : ℝ :=
  ((S.card:ℝ)-1)/(∑ i∈S,1/w i)

/-- **The interior menu value is both guaranteed and an adversarial upper bound.**
The menu has at least two labels, every payoff is positive, and the displayed value
is at most every listed payoff. A tester picks one label according to a probability
law, while its opponent vetoes one label without observing the draw. The set of
simultaneously guaranteed expected payoffs has greatest element `value S w`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan considers random oracle probes. This guarantee
for vetoed probes supplies the forward values used in the inverse audit. -/
theorem optimal {I : Type*} (S : Finset I) (w : I → ℝ) (size : 2 ≤ S.card)
    (pos : ∀ i ∈ S, 0 < w i) (active : ∀ i ∈ S, value S w ≤ w i) :
    IsGreatest {z : ℝ | ∃ p : I → ℝ,(∀ i∈S,0≤p i) ∧ (∑ i∈S,p i)=1 ∧
      ∀ i∈S,z≤(∑ j∈S,p j*w j)-p i*w i} (value S w) := by
  classical
  let H := ∑ i∈S,1/w i; let V := value S w
  have ne : S.Nonempty := card_pos.mp (by omega)
  have ph : 0<H := sum_pos (fun i hi ↦ one_div_pos.mpr (pos i hi)) ne
  have hv : V*H=(S.card:ℝ)-1 := div_mul_cancel₀ _ ph.ne'
  constructor
  · let p := fun i ↦ (1/w i)/H
    have unit : (∑ i∈S,p i)=1 := by dsimp only [p]; rw [←sum_div]; exact div_self ph.ne'
    refine ⟨p,fun i hi ↦ (div_pos (one_div_pos.mpr (pos _ hi)) ph).le,unit,?_⟩
    have row i (hi : i∈S) : p i*w i=1/H := by dsimp only [p]; field_simp [(pos i hi).ne']
    intro i hi; rw [sum_congr rfl row,row _ hi,sum_const,nsmul_eq_mul]
    change ((S.card:ℝ)-1)/H≤_; apply le_of_eq; ring
  · rintro z ⟨p,_,unit,h⟩; let W := ∑ j∈S,p j*w j
    let a := fun i ↦ 1-V*(1/w i)
    have nn i (hi : i∈S) : 0≤a i := by
      dsimp only [a]; rw [mul_one_div]
      exact sub_nonneg.mpr ((div_le_one₀ (pos i hi)).mpr (active i hi))
    have norm : (∑ i∈S,a i)=1 := by
      dsimp only [a]; rw [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one]; change _-V*H=1
      linarith only [hv]
    have bound := sum_le_sum (s:=S) (fun i hi ↦ mul_le_mul_of_nonneg_left (h i hi) (nn i hi))
    have row i (hi : i∈S) : a i*(W-p i*w i)=a i*W-p i*w i+V*p i := by
      dsimp only [a]; field_simp [(pos i hi).ne']; ring
    change (∑ i∈S,a i*z)≤∑ i∈S,a i*(W-p i*w i) at bound
    rw [←sum_mul,norm,one_mul,sum_congr rfl row,sum_add_distrib,sum_sub_distrib,←sum_mul,
      ←mul_sum,norm,unit,one_mul,mul_one] at bound
    change z≤W-W+V at bound; simpa only [sub_self,zero_add] using bound

private theorem ratios {I : Type*} [DecidableEq I] (S : Finset I) (n : ℕ) (w : I → ℝ)
    (card : S.card = n + 3) (pos : ∀ i ∈ S, 0 < w i) (active : ∀ i ∈ S, value S w < w i) :
    let a := value S w; let l := fun i ↦ value (S.erase i) w
    (∀ i∈S,0<l i ∧ l i<a) ∧ (∑ i∈S,a/l i)=((n:ℝ)+2)^2/((n:ℝ)+1) := by
  intro a l; let H := ∑ i∈S,1/w i
  have hs := card_pos.mp (show 0<S.card by omega)
  have ph : 0<H := sum_pos (fun i hi ↦ one_div_pos.mpr (pos i hi)) hs
  have n1 : 0<(n:ℝ)+1 := by positivity
  have n2 : 0<(n:ℝ)+2 := by positivity
  have base : a=((n:ℝ)+2)/H := by dsimp [a,value,H]; rw [card]; push_cast; ring
  have ah : a*H=(n:ℝ)+2 := base ▸ div_mul_cancel₀ _ ph.ne'
  have sub i (hi : i∈S) : 0<H-1/w i ∧ l i=((n:ℝ)+1)/(H-1/w i) := by
    have sz : (S.erase i).card=n+2 := by rw [card_erase_of_mem hi,card]; omega
    have ne := card_pos.mp (show 0<(S.erase i).card by omega)
    have hp := sum_pos (s := S.erase i) (f := fun j ↦ 1 / w j)
      (fun j hj ↦ one_div_pos.mpr (pos j (mem_of_mem_erase hj))) ne
    have e := sum_erase_add S (fun j ↦ 1/w j) hi
    have ex : (∑ j∈S.erase i,1/w j)=H-1/w i := by dsimp only [H]; linarith only [e]
    refine ⟨ex ▸ hp,?_⟩; dsimp only [l,value]; rw [sz,ex]; push_cast; ring
  constructor
  · intro i hi; obtain ⟨hp,e⟩ := sub i hi; rw [e]; refine ⟨div_pos n1 hp,?_⟩
    apply (div_lt_iff₀ hp).mpr; have small := (div_lt_one (pos i hi)).mpr (active i hi)
    change a/w i<1 at small; rw [←mul_one_div] at small; linarith only [ah,small]
  · have e i (hi : i∈S) : a/l i=a*((H-1/w i)/((n:ℝ)+1)) := by
      rw [(sub i hi).2]; field_simp [n1.ne',(sub i hi).1.ne']
    rw [sum_congr rfl e,←mul_sum,←sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul,card]; push_cast
    change a*((((n:ℝ)+3)*H-H)/((n:ℝ)+1))=_; field_simp [n1.ne']; linear_combination ((n:ℝ)+2)*ah

/-- **Full and leave-one-out veto values identify positive payoffs behind a common floor.**
There are at least three labels. For each candidate the full-menu value is strictly
below every listed payoff, so each one-label deletion also has an interior game.
The full value and all the named deleted-menu values are reported after adding the
same unknown constant. Matching them is equivalent to equality of that constant and
all payoffs in the menu. No value from a singleton or empty menu is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan studies oracle sampling. The inverse from the
optimal values of these veto games, including their missing common readout floor, is derived
here. -/
theorem identify {I : Type*} [DecidableEq I] (S : Finset I) (n : ℕ) (size : S.card = n + 3)
    (p q : I → ℝ) (f g : ℝ) (pos : ∀ i ∈ S, 0 < p i ∧ 0 < q i)
    (active : ∀ i ∈ S, value S p < p i ∧ value S q < q i) :
    (f+value S p=g+value S q ∧ ∀ i∈S,f+value (S.erase i) p=g+value (S.erase i) q) ↔
      f=g ∧ ∀ i∈S,p i=q i := by
  classical
  let a := value S p; let b := value S q
  let l := fun i ↦ value (S.erase i) p; let h := fun i ↦ value (S.erase i) q
  obtain ⟨lp,le⟩ := ratios S n p size (fun i hi ↦ (pos i hi).1) (fun i hi ↦ (active i hi).1)
  obtain ⟨hp,he⟩ := ratios S n q size (fun i hi ↦ (pos i hi).2) (fun i hi ↦ (active i hi).2)
  have same : (∑ i∈S,a/l i)=∑ i∈S,b/h i := le.trans he.symm
  have hs := card_pos.mp (show 0<S.card by omega)
  constructor
  · rintro ⟨base,del⟩; change f+a=g+b at base; change ∀ i∈S,f+l i=g+h i at del
    have increasing (x y v w F G : ℝ) (left : 0<v ∧ v<x) (right : 0<w) (lt : F<G)
        (total : F+x=G+y) (sub : F+v=G+w) : x/v<y/w := by
      apply (div_lt_div_iff₀ left.1 right).mpr
      have z : y=x-(G-F) := by linarith only [total]
      have u : w=v-(G-F) := by linarith only [sub]
      rw [z,u]
      nlinarith only [mul_pos (sub_pos.mpr lt) (sub_pos.mpr left.2)]
    have fg : f=g := by
      rcases lt_trichotomy f g with lt|e|gt
      · exact (sum_lt_sum_of_nonempty hs (fun i hi ↦ increasing _ _ _ _ _ _ (lp i hi)
          (hp i hi).1 lt base (del i hi))).ne same |>.elim
      · exact e
      · exact (sum_lt_sum_of_nonempty hs (fun i hi ↦ increasing _ _ _ _ _ _ (hp i hi)
          (lp i hi).1 gt base.symm (del i hi).symm)).ne same.symm |>.elim
    subst g; have cancel (T : Finset I) (big : 2≤T.card) (e : value T p=value T q) :
        (∑ i∈T,1/p i)=∑ i∈T,1/q i := by
      have nz : (T.card:ℝ)-1≠0 := by
        have v : (2:ℝ)≤T.card := by exact_mod_cast big
        linarith
      dsimp only [value,div_eq_mul_inv] at e; exact inv_inj.mp (mul_left_cancel₀ nz e)
    have full := cancel S (by omega) (add_left_cancel base)
    refine ⟨rfl,?_⟩; intro i hi
    have tail := cancel (S.erase i) (by rw [card_erase_of_mem hi]; omega)
      (add_left_cancel (del i hi))
    have one := sum_erase_add S (fun j ↦ 1/p j) hi; have two := sum_erase_add S (fun j ↦ 1/q j) hi
    rw [tail,full] at one; have inv : 1/p i=1/q i := by linarith only [one,two]
    exact inv_inj.mp (by simpa only [one_div] using inv)
  · rintro ⟨rfl,fit⟩; have eq (T : Finset I) (sub : T⊆S) : value T p=value T q := by
      dsimp only [value]
      rw [sum_congr rfl (fun j hj ↦ congrArg (fun x : ℝ ↦ 1/x) (fit j (sub hj)))]
    exact ⟨congrArg (f+·) (eq S Subset.rfl),fun i _ ↦ congrArg (f+·) (eq _ (erase_subset i S))⟩

end MathlibExt.Probability.VetoAuditPayoffReconstruction
