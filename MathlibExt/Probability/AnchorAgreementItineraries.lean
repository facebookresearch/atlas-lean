/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Bias histories hidden by repeated anchor agreement

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan uses independent repeated trials. The inverse-history count
for agreement censoring at fixed survival rates is local.
-/

@[expose] public section

namespace MathlibExt.Probability.AnchorAgreementItineraries
open Finset

/-- **A hidden-anchor agreement history with uniform interior survival.**
The fair anchor is a hidden sign. Each independent report has signed bias in $(-1,1)$;
retain only if it matches the anchor. Write the newest report first. The oldest comparison
survives with probability one half and its report bias becomes the posterior anchor bias.
Every further comparison must have the same survival probability $(1-d)/2$. From a
posterior $x$ this requires report bias $b$ with $xb=-d$, and the new posterior is
$(x+b)/(1-d)$. The last argument is the terminal posterior. The empty history is excluded.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan discusses independent repetitions. The stopped hidden-anchor
sampling law is defined here. -/
def accepts (d : ℝ) : List ℝ → ℝ → Prop
  | [], _ => False
  | [a], y => a=y ∧ a∈Set.Ioo (-1) 1
  | b::c::s, y => ∃ x∈Set.Ioo (-1:ℝ) 1, accepts d (c::s) x ∧ b∈Set.Ioo (-1) 1 ∧
      x*b= -d ∧ (1-d)*y=x+b

private theorem branch (d y : ℝ) (hd : d ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo (-1) 1) :
    ∃ u v : ℝ, d<u ∧ u<1 ∧ -1<v ∧ v< -d ∧
      ∀ x b : ℝ, (x∈Set.Ioo (-1) 1 ∧ b∈Set.Ioo (-1) 1 ∧ x*b= -d ∧ (1-d)*y=x+b) ↔
        (x=u ∧ b=v) ∨ (x=v ∧ b=u) := by
  let P := fun t : ℝ ↦ t^2-(1-d)*y*t-d
  have cont : Continuous P := by dsimp [P]; fun_prop
  have pd : P d<0 := by
    have h := mul_pos (mul_pos hd.1 (sub_pos.mpr hd.2)) (show 0<1+y by linarith only [hy.1])
    dsimp [P]; nlinarith only [h]
  have p1 : 0<P 1 := by dsimp [P]; nlinarith only [mul_pos (sub_pos.mpr hd.2) (sub_pos.mpr hy.2)]
  have pm : P (-d)<0 := by
    dsimp [P]
    nlinarith only [mul_pos (mul_pos hd.1 (sub_pos.mpr hd.2)) (sub_pos.mpr hy.2)]
  have pl : 0<P (-1) := by
    dsimp [P]
    nlinarith only [mul_pos (sub_pos.mpr hd.2) (show 0<1+y by linarith only [hy.1])]
  obtain ⟨u,hu,eu⟩ := intermediate_value_Ioo hd.2.le cont.continuousOn ⟨pd,p1⟩
  obtain ⟨v,hv,ev⟩ := intermediate_value_Ioo' (neg_le_neg hd.2.le) cont.continuousOn ⟨pm,pl⟩
  have ne : u≠v := by intro eq; linarith only [hu.1,hv.2,hd.1,eq]
  dsimp [P] at eu ev
  have a : (u-v)*(u+v-(1-d)*y)=0 := by linarith only [eu,ev]
  have sum := sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_left (sub_ne_zero.mpr ne))
  have prod : u*v= -d := by linear_combination u*sum-eu
  refine ⟨u,v,hu.1,hu.2,hv.1,hv.2,fun x b ↦ ?_⟩
  constructor
  · rintro ⟨_,_,mul,tot⟩
    have equal : (x-u)*(x-v)=0 := by linear_combination -x*(tot+sum)-mul+prod
    rcases mul_eq_zero.mp equal with e|e
    · left; have z := sub_eq_zero.mp e; exact ⟨z,by linarith only [z,tot,sum]⟩
    · right; have z := sub_eq_zero.mp e; exact ⟨z,by linarith only [z,tot,sum]⟩
  · have left : u∈Set.Ioo (-1) 1 := ⟨by linarith only [hu.1,hd.1],hu.2⟩
    have right : v∈Set.Ioo (-1) 1 := ⟨hv.1,by linarith only [hv.2,hd.1]⟩
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨left,right,prod,sum.symm⟩
    · exact ⟨right,left,by rwa [mul_comm],by rwa [add_comm,eq_comm]⟩

/-- **Each extra sub-half survival depth doubles the number of compatible bias schedules.**
Fix $0<d<1$ and any terminal posterior bias strictly between minus one and one. In the
hidden fair-anchor experiment, require first-step survival one half and survival
$(1-d)/2$ at each later step. Among lists of $n+1$ independent report biases there are
exactly $2^n$ with these observations and this same terminal posterior. List positions
are named: reflecting all signs is not identified with the original schedule. A zero
terminal posterior restores the fair anchor, so repeating such a schedule introduces
no new dependence on the choice among its compatible histories.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan considers independent repeated samples. The multiplicity of
bias schedules compatible with a stopped agreement survey is local. -/
theorem histories (d : ℝ) (hd : d ∈ Set.Ioo 0 1) (n : ℕ) (y : ℝ) (hy : y ∈ Set.Ioo (-1) 1) :
    ∃ S : Finset (List ℝ), (∀ w,w∈S ↔ w.length=n+1 ∧ accepts d w y) ∧ S.card=2^n := by
  classical
  induction n generalizing y with
  | zero =>
    refine ⟨{[y]},?_,by simp⟩; intro w
    cases w with
    | nil => simp [accepts]
    | cons c l => cases l <;> simp [accepts]; grind
  | succ n ih =>
    obtain ⟨u,v,lu,uu,lv,uv,law⟩ := branch d y hd hy
    have hu : u∈Set.Ioo (-1) 1 := ⟨by linarith only [hd.1,lu],uu⟩
    have hv : v∈Set.Ioo (-1) 1 := ⟨lv,by linarith only [hd.1,uv]⟩
    obtain ⟨U,memU,szU⟩ := ih u hu; obtain ⟨V,memV,szV⟩ := ih v hv
    let A := U.image (List.cons v); let B := V.image (List.cons u)
    have neq : v≠u := by intro z; linarith only [z,lu,uv,hd.1]
    have split (b : ℝ) (s : List ℝ) (ne : s≠[]) : accepts d (b::s) y ↔
        (b=v ∧ accepts d s u) ∨ (b=u ∧ accepts d s v) := by
      obtain ⟨c,w,rfl⟩ := List.exists_cons_of_ne_nil ne; constructor
      · rintro ⟨x,hx,prior,hb,m,t⟩; rcases (law x b).1 ⟨hx,hb,m,t⟩ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact Or.inl ⟨rfl,prior⟩
        · exact Or.inr ⟨rfl,prior⟩
      · rintro (⟨e,prior⟩|⟨e,prior⟩)
        · obtain ⟨hx,hb,m,t⟩ := (law u b).2 (Or.inl ⟨rfl,e⟩); exact ⟨u,hx,prior,hb,m,t⟩
        · obtain ⟨hx,hb,m,t⟩ := (law v b).2 (Or.inr ⟨rfl,e⟩); exact ⟨v,hx,prior,hb,m,t⟩
    refine ⟨A∪B,?_,?_⟩
    · intro w; rw [mem_union]; cases w with
      | nil => simp [A,B]
      | cons b s =>
        have m (T : Finset (List ℝ)) (c : ℝ) : b::s∈T.image (List.cons c) ↔ b=c ∧ s∈T := by
          simp [mem_image,eq_comm,and_left_comm]
        change (_∈U.image _ ∨ _∈V.image _) ↔ _; rw [m,m,memU,memV]; by_cases z : s=[]
        · subst s; simp
        · rw [split b s z]; simp only [List.length_cons,Nat.succ.injEq]; tauto
    · have disj : Disjoint A B := disjoint_left.mpr (fun z hz h ↦ by
        obtain ⟨s,_,rfl⟩ := mem_image.mp hz; obtain ⟨t,_,eq⟩ := mem_image.mp h
        exact neq (List.cons.inj eq).1.symm)
      rw [card_union_of_disjoint disj]; dsimp [A,B]
      rw [card_image_of_injective _ List.cons_injective,card_image_of_injective _
          List.cons_injective,szU,szV,pow_succ]
      omega

end MathlibExt.Probability.AnchorAgreementItineraries
