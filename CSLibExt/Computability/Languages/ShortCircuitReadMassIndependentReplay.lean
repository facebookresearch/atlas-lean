/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # Independent replay of short-circuit marginals -/

@[expose] public section
namespace ReadMass

/-- **An ordered split continues to the right child on the indicated left truth value.**
True means conjunction; false means disjunction. Each leaf is a distinct input occurrence.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
ordered binary forks. The short-circuit shape is local. Defined here. -/
inductive Shape where
  | tip
  | fork (onTrue : Bool) (left right : Shape)

/-- **A leaf address uses false for a left turn and true for a right turn.**
The predicate singles out complete paths, not internal addresses.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary parses. The address predicate is local. Defined here. -/
def tipAt : Shape → List Bool → Prop
  | .tip,u => u=[]
  | .fork _ _ _,[] => False
  | .fork _ l r,b::u => if b then tipAt r u else tipAt l u

/-- **Linear flow records the visited mass and the visited true mass at each address.**
The left child is always visited when the parent is. The right child is visited
on the specified left outcome. These are balance identities for actual runs and
therefore apply to mixtures even if their input leaves are correlated.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary trees. The visit and output flow test is local. Defined here. -/
def flow : Shape → (List Bool → ℚ) → (List Bool → ℚ) → Prop
  | .tip,R,T => 0≤T [] ∧ T []≤R []
  | .fork c l r,R,T => R [false]=R [] ∧ R [true]=(if c then T [false] else R []-T [false]) ∧
      T []=(if c then T [true] else T [false]+T [true]) ∧
      flow l (fun u => R (false::u)) (fun u => T (false::u)) ∧
      flow r (fun u => R (true::u)) (fun u => T (true::u))

/-- **Independent leaf biases determine the root truth probability of an ordered parse.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
binary parse structure. The product evaluation convention is local. Defined here. -/
def truth : Shape → (List Bool → ℚ) → ℚ
  | .tip,p => p []
  | .fork c l r,p => let a:=truth l (fun u => p (false::u)); let b:=truth r (fun u => p (true::u))
                      if c then a*b else a+(1-a)*b

/-- **A product replay respects the given visit frequencies and the supplied root success mass.**
Only leaf biases must be probabilities. Child-entry readings are first-leaf
readings in their own subtree. The empty address denotes the root.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
ordered forks. The replay predicate is local. Defined here. -/
def replay : Shape → (List Bool → ℚ) → (List Bool → ℚ) → ℚ → Prop
  | .tip,R,p,y => 0≤p [] ∧ p []≤1 ∧ R []*p []=y
  | .fork c l r,R,p,y => let P:=fun u => p (false::u); let Q:=fun u => p (true::u)
      let a:=truth l P; let b:=truth r Q
      R [false]=R [] ∧ R [true]=R []*(if c then a else 1-a) ∧
      y=R []*(if c then a*b else a+(1-a)*b) ∧
      replay l (fun u => R (false::u)) P (R [false]*a) ∧
      replay r (fun u => R (true::u)) Q (R [true]*b)

/-- **Every feasible trace flow has a product replay; reached leaf biases are forced.**
Visit masses are nonnegative. Supply any compatible flow, with its observed root
success mass, not the joint distribution of the leaves. An independent replay
has these same observations exactly when each leaf bias is a probability and
its product with that leaf's visited mass equals its visited true mass in the
flow. In particular an independent replay always exists. Positive visit mass
forces the bias; zero visit mass leaves every bias in the unit interval possible.
This does not claim to reproduce joint trace frequencies.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
ordered binary parses. The inverse and independent replay are local. Proved here. -/
theorem inverse (s : Shape) (R T : List Bool → ℚ) (nonneg : ∀ u, 0 ≤ R u) (ok : flow s R T) :
    (∀ p,replay s R p (T []) ↔ ∀ u,tipAt s u →
      0≤p u ∧ p u≤1 ∧ R u*p u=T u) ∧ ∃ p,replay s R p (T []) := by
  have facts S (r t p : List Bool → ℚ) (h : flow S r t) :
      (replay S r p (t []) ↔ ∀ u,tipAt S u → 0≤p u ∧ p u≤1 ∧ r u*p u=t u) ∧
      (replay S r p (t []) → r []*truth S p=t []) := by
    induction S generalizing r t p with
    | tip => simp [tipAt,replay,truth]
    | fork c l v il iv =>
      obtain ⟨left,right,total,hl,hr⟩ := h
      have L := il _ _ (fun u => p (false::u)) hl; have V := iv _ _ (fun u => p (true::u)) hr
      let a := truth l (fun u => p (false::u)); let b := truth v (fun u => p (true::u))
      have pair : (∀ u,tipAt (.fork c l v) u → 0≤p u ∧ p u≤1 ∧ r u*p u=t u) ↔
          (∀ u,tipAt l u → 0≤p (false::u) ∧ p (false::u)≤1 ∧
            r (false::u)*p (false::u)=t (false::u)) ∧
          (∀ u,tipAt v u → 0≤p (true::u) ∧ p (true::u)≤1 ∧
            r (true::u)*p (true::u)=t (true::u)) := by
        constructor
        · intro all; exact ⟨fun u => all (false::u),fun u => all (true::u)⟩
        · rintro ⟨f,g⟩ u e; cases u with
          | nil => exact False.elim e
          | cons k u => cases k
                        · exact f u e
                        · exact g u e
      refine ⟨?_,fun hv => hv.2.2.1.symm⟩; rw [pair,←L.1,←V.1]; dsimp only [replay]
      constructor
      · rintro ⟨_,rr,tt,h1,h2⟩
        change r [true]=r []*(if c then a else 1-a) at rr
        change t []=r []*(if c then a*b else a+(1-a)*b) at tt
        have la : r [false]*a=t [false] := by
          rw [left]
          cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true] at rr right <;> linarith
        have vb : r [true]*b=t [true] := by
          rw [left] at la
          cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true] at rr tt total
          · linear_combination b*rr+total-tt-la
          · linear_combination b*rr+total-tt
        exact ⟨la ▸ h1,vb ▸ h2⟩
      · rintro ⟨h1,h2⟩; have la : r [false]*a=t [false] := L.2 h1
        have vb : r [true]*b=t [true] := V.2 h2
        refine ⟨left,?_,?_,la.symm ▸ h1,vb.symm ▸ h2⟩
        · rw [left] at la; change r [true]=r []*(if c then a else 1-a)
          cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true] at right ⊢ <;> linarith
        · rw [left] at la; change t []=r []*(if c then a*b else a+(1-a)*b)
          cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true] at total right ⊢
          · linear_combination total-vb+b*right-(1-b)*la
          · linear_combination total-vb+b*right-b*la
  have char p := (facts _ R T p ok).1
  refine ⟨char,?_⟩; let p := fun u => if R u=0 then 0 else T u/R u
  have bounds S (r t : List Bool → ℚ) (h : flow S r t) u (e : tipAt S u) : 0≤t u ∧ t u≤r u := by
    induction S generalizing r t u with
    | tip => obtain rfl := e; exact h
    | fork c l v il iv => cases u with
      | nil => exact False.elim e
      | cons q u => cases q
                    · exact il _ _ h.2.2.2.1 _ e
                    · exact iv _ _ h.2.2.2.2 _ e
  refine ⟨p,(char p).2 ?_⟩; intro u hu; obtain ⟨lo,hi⟩ := bounds _ R T ok u hu
  dsimp only [p]; split_ifs with z
  · rw [z] at hi ⊢; exact ⟨le_rfl,by decide,by linarith⟩
  · have pos := lt_of_le_of_ne (nonneg u) (Ne.symm z)
    exact ⟨div_nonneg lo pos.le,(div_le_one pos).2 hi,by field_simp⟩

/-- **Even a mixture of correlated execution flows has a replay with identifiable reached biases.**
Take a finite nonnegative mixture of feasible flows on one shape. Besides the
root true mass, retain visit masses only. The aggregate flow is feasible and
has an independent replay. Any other feasible accounting with these visit
masses and the same root true mass gives exactly the same visited true mass at
each leaf. No conditioning on a positive-probability trace is required.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered binary forks. The mixture closure and leaf-mass inverse are local. Proved
here. -/
theorem pooled {J : Type*} [Fintype J] (s : Shape) (w : J → ℚ) (pos : ∀ j, 0 ≤ w j)
    (R T : J → List Bool → ℚ) (nn : ∀ j u, 0 ≤ R j u) (ok : ∀ j, flow s (R j) (T j)) :
    let r := fun u => ∑ j,w j*R j u
    let t := fun u => ∑ j,w j*T j u
    flow s r t ∧ (∃ p,replay s r p (t [])) ∧ ∀ h,flow s r h → h []=t [] →
      ∀ u,tipAt s u → h u=t u := by
  classical
  intro r t
  have mix S (a b : J → List Bool → ℚ) (g : ∀ j,flow S (a j) (b j)) :
      flow S (fun u => ∑ j,w j*a j u) (fun u => ∑ j,w j*b j u) := by
    induction S generalizing a b with
    | tip => exact ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (pos j) (g j).1),
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (g j).2 (pos j))⟩
    | fork c l v il iv =>
      refine ⟨Finset.sum_congr rfl (fun j _ => congrArg (w j*·) (g j).1),?_,?_,
        il _ _ (fun j => (g j).2.2.2.1),iv _ _ (fun j => (g j).2.2.2.2)⟩
      · cases c
        · change (∑ j,w j*a j [true])=(∑ j,w j*a j [])-(∑ j,w j*b j [false])
          rw [←Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _
          have e : a j [true]=a j []-b j [false] := (g j).2.1; rw [e]; ring
        · exact Finset.sum_congr rfl (fun j _ => congrArg (w j*·) (g j).2.1)
      · cases c
        · change (∑ j,w j*b j [])=(∑ j,w j*b j [false])+(∑ j,w j*b j [true])
          rw [←Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _
          have e : b j []=b j [false]+b j [true] := (g j).2.2.1; rw [e]; ring
        · exact Finset.sum_congr rfl (fun j _ => congrArg (w j*·) (g j).2.2.1)
  have unique S (a b c : List Bool → ℚ) (x : flow S a b) (y : flow S a c) (eq : b []=c []) u
      (hit : tipAt S u) : b u=c u := by
    induction S generalizing a b c u with
    | tip => obtain rfl := hit; exact eq
    | fork d l v il iv =>
      have lb : b [false]=c [false] := by
        have p := x.2.1; have q := y.2.1; cases d <;> simp_all
      have rb : b [true]=c [true] := by
        have p := x.2.2.1; have q := y.2.2.1; cases d <;> simp_all
      cases u with
      | nil => exact False.elim hit
      | cons k u => cases k
                    · exact il _ _ _ x.2.2.2.1 y.2.2.2.1 lb _ hit
                    · exact iv _ _ _ x.2.2.2.2 y.2.2.2.2 rb _ hit
  have f := mix _ _ _ ok
  have h0 u : 0≤r u := Finset.sum_nonneg (fun j _ => mul_nonneg (pos j) (nn j u))
  exact ⟨f,(inverse s r t h0 f).2,
    fun h g eq u e => unique _ _ _ _ g f eq u e⟩

/-- **Infer visited true masses from visits and the root success mass, without internal outcomes.**
At an AND fork the right reach is the left true mass, while at an OR fork the
right reach is the left false mass. Values beyond a leaf are irrelevant.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered forks. The internal mass decoder is local. Defined here. -/
def infer : Shape → (List Bool → ℚ) → ℚ → List Bool → ℚ
  | .tip,_,y,_ => y
  | .fork _ _ _,_,y,[] => y
  | .fork c l _,R,_,false::u => infer l (fun i => R (false::i))
      (if c then R [true] else R []-R [true]) u
  | .fork c _ v,R,y,true::u => infer v (fun i => R (true::i))
      (if c then y else y-(R []-R [true])) u

/-- **Feasibility can be tested on the inferred masses without guessing latent leaf biases.**
Given nonnegative visits and one root success mass, the inferred ledger must pass
the linear flow test. This condition is sufficient as well as necessary.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
binary trees. The report-only feasibility test is local. Proved here. -/
theorem feasible (s : Shape) (R : List Bool → ℚ) (y : ℚ) (nn : ∀ u, 0 ≤ R u) :
    (∃ p,replay s R p y) ↔ flow s R (infer s R y) := by
  have root S r (t : ℚ) : infer S r t []=t := by cases S <;> rfl
  constructor
  · rintro ⟨p,ok⟩; induction s generalizing R p y with
    | tip => obtain ⟨low,hi,rfl⟩ := ok; exact ⟨mul_nonneg (nn _) low,by
               have e := mul_le_mul_of_nonneg_left hi (nn []); simpa [infer] using e⟩
    | fork c l v il iv =>
      let P := fun u => p (false::u); let Q := fun u => p (true::u)
      let a := truth l P; let b := truth v Q
      let L := if c then R [true] else R []-R [true]
      let V := if c then y else y-(R []-R [true])
      obtain ⟨left,right,top,hl,hv⟩ := ok
      change R [true]=R []*(if c then a else 1-a) at right
      change y=R []*(if c then a*b else a+(1-a)*b) at top
      have le : L=R [false]*a := by rw [left]; cases c <;> simp_all [L]; linarith
      have re : V=R [true]*b := by dsimp only [V]; rw [right,top]; cases c <;> simp <;> ring
      have ll := il _ _ (fun u => nn (false::u)) P hl
      have rr := iv _ _ (fun u => nn (true::u)) Q hv
      change flow l _ (infer l _ (R [false]*a)) at ll
      change flow v _ (infer v _ (R [true]*b)) at rr
      rw [←le] at ll; rw [←re] at rr
      refine ⟨left,?_,?_,ll,rr⟩
      · change R [true]=(if c then infer l _ L [] else R []-infer l _ L [])
        rw [root]; cases c <;> simp [L]
      · change y=(if c then infer v _ V [] else infer l _ L []+infer v _ V [])
        rw [root,root]; cases c <;> simp [V,L]
  · intro ok; simpa only [root] using (inverse s R (infer s R y) nn ok).2

end ReadMass
