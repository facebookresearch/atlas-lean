/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! # Moving a parse root with separate access charges at the tips -/

@[expose] public section
namespace RootFee

/-- **Inserting a unit of travel at a proposed root edge charges separated leaves.**
An arbitrary shared unrooted path length may be added to both candidate bills:
it cancels on comparison. Here only the root increment and two terminal fees
are shown. Self-pairs are not observed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
full binary parse forks. The root-edge readout is local. Defined here. -/
def bill {I : Type*} (shore : I → Bool) (fee : I → ℚ) (i j : I) :=
  fee i+fee j+if shore i=shore j then 0 else 1

/-- **Root-edge separation after fitting arbitrary endpoint fees takes three exact values.**
Compare two unit subdivisions of compatible edges by choosing their disjoint
outer sides. Each outer side contains a named leaf and at least one further
leaf lies between them. All distinct leaf pairs are read, with no restriction
on the number of leaves or repeated fee values. The least uniform discrepancy
is zero when both outer sides are singletons, one half when just one is a
singleton, and two thirds when neither is. Every stated bound is attained.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
binary parse trees. The sharp leaf-fee obstruction on compatible cuts is local. Proved here. -/
theorem margin {I : Type*} (a b : I → Bool) (disjoint : ∀ i, a i = true → b i = false)
    (l r m : I) (la : a l = true) (rb : b r = true) (ma : a m = false) (mb : b m = false)
    (A B : Bool) (richA : A = true ↔ ∃ k, k ≠ l ∧ a k = true)
    (richB : B = true ↔ ∃ k, k ≠ r ∧ b k = true) (e : ℚ) :
    (∃ f g : I → ℚ, ∀ i j, i ≠ j → |bill a f i j-bill b g i j| ≤ e) ↔
      (if A && B then 2/3 else if A || B then 1/2 else 0) ≤ e := by
  classical
  have lb:=disjoint l la; have ra : a r=false := by cases eq : a r <;> grind
  constructor
  · rintro ⟨f,g,h⟩
    let d:=fun i => g i-f i
    have band i j (ne : i≠j) :
        |((if a i=a j then 0 else 1)-(if b i=b j then 0 else 1))-(d i+d j)|≤e := by
      have p:=h i j ne; dsimp [bill] at p; dsimp [d]; convert p using 1; ring_nf
    have lr:=band l r (by grind); have lm:=band l m (by grind); have rm:=band r m (by grind)
    simp only [la,lb,ra,rb,ma,mb,Bool.true_eq_false,Bool.false_eq_true,ite_false,ite_true,
      sub_self,zero_sub,sub_zero] at lr lm rm
    have ar:=abs_le.mp lr; have am:=abs_le.mp lm; have bm:=abs_le.mp rm
    cases A <;> cases B <;> simp only [Bool.false_eq_true,true_iff,
      Bool.and_true,Bool.and_false,Bool.or_true,Bool.or_false,ite_true,ite_false] at richA richB ⊢
    · exact le_trans (abs_nonneg _) lm
    · obtain ⟨k,kr,kb⟩:=richB; have ka : a k=false := by cases eq : a k <;> grind
      have rk:=band r k (Ne.symm kr); have km:=band k m (by grind); have lk:=band l k (by grind)
      simp only [ka,kb,la,lb,ma,mb,ra,rb] at rk km lk
      norm_num at rk km lk
      linarith [am.2,bm.1,(abs_le.mp rk).2,(abs_le.mp lk).1]
    · obtain ⟨k,kl,ka⟩:=richA; have kb:=disjoint k ka
      have lk:=band l k (Ne.symm kl); have kr:=band k r (by grind)
      simp [ka,kb,la,lb,ra,rb] at lk kr
      linarith [am.2,bm.1,(abs_le.mp lk).1,(abs_le.mp kr).2]
    · obtain ⟨k,kl,ka⟩:=richA; obtain ⟨u,ur,ub⟩:=richB; have kb:=disjoint k ka
      have ua : a u=false := by cases eq : a u <;> grind
      have lk:=band l k (Ne.symm kl); have ru:=band r u (Ne.symm ur)
      have km:=band k m (by grind); have um:=band u m (by grind)
      simp [la,lb,ma,mb,rb,ra,ka,kb,ua,ub] at lk ru km um
      linarith [am.2,bm.1,(abs_le.mp lk).1,(abs_le.mp lk).2,(abs_le.mp ru).1,(abs_le.mp ru).2,
        (abs_le.mp km).1,(abs_le.mp km).2,(abs_le.mp um).1,(abs_le.mp um).2]
  · intro lo
    let fee:=fun i => if A && B then (if a i then 1/3 else if b i then -(1/3) else 0 : ℚ)
      else if A then (if a i then 1/4 else if b i then -(3/4) else 1/4)
      else if B then (if b i then -(1/4) else if a i then 3/4 else -(1/4))
      else (if a i then 1 else if b i then -1 else 0)
    refine ⟨0,fee,?_⟩; intro i j ne
    have sameA : A=false → a i=true → a j=true → False := by
      intro no ai aj; have only k (v : a k=true) : k=l := by
        by_contra n; have h:=richA.mpr ⟨k,n,v⟩; grind
      exact ne ((only i ai).trans (only j aj).symm)
    have sameB : B=false → b i=true → b j=true → False := by
      intro no bi bj; have only k (v : b k=true) : k=r := by
        by_contra n; have h:=richB.mpr ⟨k,n,v⟩; grind
      exact ne ((only i bi).trans (only j bj).symm)
    have di:=disjoint i; have dj:=disjoint j
    cases A <;> cases B <;> cases ai : a i <;> cases aj : a j <;>
      cases bi : b i <;> cases bj : b j <;>
        first | solve | grind | norm_num [bill,fee,ai,aj,bi,bj] at lo ⊢; linarith

end RootFee
