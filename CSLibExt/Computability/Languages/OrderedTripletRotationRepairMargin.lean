/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # A one-rotation rival for ordered leaf-triple observations -/

@[expose] public section
namespace TripletTurn

/-- **A fork names the gap immediately following its left child.**
A leaf needs no stored label because its position is fixed by the enclosing gaps.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
ordered binary parses. The gap representation is local. Defined here. -/
inductive Tree where
  | leaf | fork (gap : Nat) (left right : Tree)
  deriving DecidableEq

/-- **The leaves of a valid bracketing occupy an inclusive interval of positions.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary forks with ordered yields. The interval convention is local. Defined here. -/
def valid : Tree → Nat → Nat → Prop
  | .leaf,l,r => l=r
  | .fork a u v,l,r => l≤a ∧ a<r ∧ valid u l a ∧ valid v (a+1) r

/-- **An ordered leaf triple reports whether the left pair joins first.**
The first fork separating the two outer leaves decides which side contains
the middle leaf. Only triples of distinct positions in increasing order are used.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
binary parse structure. The triple readout is local. Defined here. -/
def leftPair : Tree → Nat → Nat → Nat → Bool
  | .leaf,_,_,_ => false
  | .fork a u v,i,j,k => if k ≤ a then leftPair u i j k else
      if a < i then leftPair v i j k else decide (j≤a)

/-- **One planar rotation reassociates three consecutive subparses.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
full binary bracketings. The rotation relation is local. Defined here. -/
inductive rotate : Tree → Tree → Prop
  | left a b l m r : rotate (.fork b (.fork a l m) r) (.fork a l (.fork b m r))
  | right a b l m r : rotate (.fork a l (.fork b m r)) (.fork b (.fork a l m) r)
  | belowL g r {x y} (step : rotate x y) : rotate (.fork g x r) (.fork g y r)
  | belowR g l {x y} (step : rotate x y) : rotate (.fork g l x) (.fork g l y)

private theorem promote (T : Tree) (l h s : Nat) (ok : valid T l h) (lo : l ≤ s) (hi : s < h)
    (notRoot : ∀ a b, T ≠ .fork s a b) : ∃ U, rotate T U ∧ U ≠ T ∧ valid U l h ∧
      ∀ i j k, i < j → j < k → leftPair T i j k ≠ leftPair U i j k →
        i ≤ s ∧ s < k ∧ leftPair U i j k = decide (j ≤ s) := by
  induction T generalizing l h with
  | leaf => change l=h at ok; omega
  | fork g a b ia ib =>
    obtain ⟨lg,gh,oa,ob⟩:=ok; have ne : s≠g := by rintro rfl; exact notRoot _ _ rfl
    rcases lt_or_gt_of_ne ne with sg|gs
    · by_cases ready : ∃ x y,a=.fork s x y
      · obtain ⟨x,y,rfl⟩:=ready; obtain ⟨_,_,ox,oy⟩:=oa
        refine ⟨_,.left ..,by simp [sg.ne],⟨lo,hi,ox,sg,gh,oy,ob⟩,?_⟩
        intro i j k ij jk diff; simp only [leftPair] at diff ⊢; split_ifs at * <;> grind
      · obtain ⟨u,step,ua,vu,changes⟩:=ia l g oa lo sg (by simpa using ready)
        refine ⟨_,.belowL _ _ step,by simp [ua],⟨lg,gh,vu,ob⟩,?_⟩
        intro i j k ij jk diff; dsimp only [leftPair] at diff ⊢; split_ifs at * <;> grind
    · by_cases ready : ∃ x y,b=.fork s x y
      · obtain ⟨x,y,rfl⟩:=ready; obtain ⟨_,_,ox,oy⟩:=ob
        refine ⟨_,.right ..,by simp [gs.ne.symm],⟨lo,hi,⟨lg,gs,oa,ox⟩,oy⟩,?_⟩
        intro i j k ij jk diff; simp only [leftPair] at diff ⊢; split_ifs at * <;> grind
      · obtain ⟨u,step,ub,vu,changes⟩:=ib (g+1) h ob gs hi (by simpa using ready)
        refine ⟨_,.belowR _ _ step,by simp [ub],⟨lg,gh,oa,vu⟩,?_⟩
        intro i j k ij jk diff; dsimp only [leftPair] at diff ⊢; split_ifs at * <;> grind

private theorem neighbor (t v : Tree) (l h : Nat) (vt : valid t l h) (vv : valid v l h)
    (ne : v ≠ t) :
    ∃ u, rotate t u ∧ valid u l h ∧ u ≠ t ∧ ∀ i j k, i < j → j < k →
      leftPair v i j k = leftPair t i j k → leftPair u i j k = leftPair t i j k := by
  induction t generalizing l h v with
  | leaf => cases v with | leaf => contradiction | fork g x y => dsimp [valid] at *; omega
  | fork g x y ix iy =>
    obtain ⟨lg,gh,vx,vy⟩:=vt; cases v with
    | leaf => dsimp [valid] at vv; omega
    | fork s X Y =>
      obtain ⟨ls,sh,ox,oy⟩:=vv; by_cases sg : s=g
      · subst s; by_cases xl : X=x
        · subst X; have diff : Y≠y := fun e => ne (e ▸ rfl)
          obtain ⟨u,r,o,n,safe⟩:=iy Y (g+1) h vy oy diff
          refine ⟨_,.belowR _ _ r,⟨lg,gh,vx,o⟩,by simp [n],?_⟩
          intro i j k ij jk; dsimp only [leftPair]; split_ifs <;> grind
        · obtain ⟨u,r,o,n,safe⟩:=ix X l g vx ox xl
          refine ⟨_,.belowL _ _ r,⟨lg,gh,o,vy⟩,by simp [n],?_⟩
          intro i j k ij jk; dsimp only [leftPair]; split_ifs <;> grind
      · obtain ⟨u,r,n,o,safe⟩:=promote (.fork g x y) l h s ⟨lg,gh,vx,vy⟩ ls sh
          (by simp [Ne.symm sg])
        refine ⟨u,r,o,n,?_⟩; intro i j k ij jk agree; by_contra! change'
        obtain ⟨low,high,new⟩:=safe i j k ij jk (Ne.symm change')
        have other : leftPair (.fork s X Y) i j k=decide (j≤s) := by
          simp [leftPair,high.not_ge,low.not_gt]
        exact change' (new.trans (other.symm.trans agree))

/-- **Every different ordered parse spoils all observations lost by one reference rotation.**
Only the side of the middle leaf is reported, never the winning split position.
For arbitrary selected triples with repeated queries and nonnegative prices,
the budget at which the reference bracketing becomes ambiguous is attained by
one local reassociation. The rotation may be chosen inside a proper subtree.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
ordered binary parses. The robust one-rotation reduction is local. Proved here. -/
theorem audit {J : Type*} [Fintype J] (T : Tree) (l h : Nat) (ok : valid T l h)
    (a b c : J → Nat) (abc : ∀ z, a z < b z ∧ b z < c z) (fee : J → Nat) :
    let lost := fun U => ∑ z,
      if leftPair U (a z) (b z) (c z)=leftPair T (a z) (b z) (c z) then 0 else fee z
    ∀ B,(∃ V,valid V l h ∧ V≠T ∧ lost V≤B) ↔ ∃ U,rotate T U ∧ valid U l h ∧ U≠T ∧ lost U≤B := by
  intro lost B; constructor
  · rintro ⟨v,o,ne,cap⟩; obtain ⟨u,r,p,n,keep⟩:=neighbor T v l h ok o ne
    refine ⟨u,r,p,n,le_trans ?_ cap⟩; apply Finset.sum_le_sum; intro z _
    have k:=keep (a z) (b z) (c z) (abc z).1 (abc z).2; split_ifs <;> grind
  · rintro ⟨u,_,p,n,c⟩; exact ⟨u,p,n,c⟩

private theorem distinguish (t v : Tree) (l h : Nat) (vt : valid t l h) (vv : valid v l h)
    (ne : t ≠ v) : ∃ i j k, l ≤ i ∧ i < j ∧ j < k ∧ k ≤ h ∧
      leftPair t i j k ≠ leftPair v i j k := by
  induction t generalizing v l h with
  | leaf => cases v with | leaf => contradiction | fork s X Y => dsimp [valid] at *; omega
  | fork g x y ix iy =>
    obtain ⟨lg,gh,ox,oy⟩:=vt; cases v with
    | leaf => dsimp [valid] at vv; omega
    | fork s X Y =>
      obtain ⟨ls,sh,vx,vy⟩:=vv
      rcases lt_trichotomy g s with lt|rfl|gt
      · refine ⟨l,s,h,by omega,by omega,by omega,le_rfl,?_⟩
        simp [leftPair,gh.not_ge,sh.not_ge,lg.not_gt,ls.not_gt,lt.not_ge]
      · by_cases same : x=X
        · subst X; have d : y≠Y := fun e => ne (e ▸ rfl)
          obtain ⟨i,j,k,li,ij,jk,kh,dis⟩:=iy Y (g+1) h oy vy d
          refine ⟨i,j,k,by omega,ij,jk,kh,?_⟩
          simpa [leftPair,show ¬ k ≤ g by omega,show g < i by omega] using dis
        · obtain ⟨i,j,k,li,ij,jk,kg,dis⟩:=ix X l g ox vx same
          exact ⟨i,j,k,li,ij,jk,by omega,by simpa [leftPair,kg] using dis⟩
      · refine ⟨l,g,h,by omega,by omega,by omega,le_rfl,?_⟩
        simp [leftPair,gh.not_ge,sh.not_ge,lg.not_gt,ls.not_gt,gt.not_ge]

/-- **Two parses are joined by rotations that never change a triple report back.**
On the route to a prescribed rival, each step settles some still incorrect
triple, and leaves every previously correct comparison correct. Thus even after
fixing arbitrarily many triple readings, all remaining parses are connected
by rotations that respect them. This concerns one-bit reports, not observations
of the named root gap of every queried interval.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
ordered bracketings. The monotone connection under partial reports is local. Proved here. -/
theorem connect (t v : Tree) (l h : Nat) (vt : valid t l h) (vv : valid v l h) :
    Relation.ReflTransGen (fun a b => rotate a b ∧ valid b l h ∧
      ∀ i j k, i < j → j < k → leftPair a i j k = leftPair v i j k →
        leftPair b i j k = leftPair v i j k) t v := by
  classical
  let miss := fun a => (Finset.univ : Finset (Fin (h+1) × Fin (h+1) × Fin (h+1))).filter
    (fun (i,j,k) => i<j ∧ j<k ∧ leftPair a i j k≠leftPair v i j k)
  generalize eq : (miss t).card=n
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    by_cases same : t=v; · subst v; exact .refl
    obtain ⟨u,step,vu,ne,keep⟩:=neighbor t v l h vt vv (Ne.symm same)
    have save i j k ij jk (eq : leftPair t i j k=leftPair v i j k) :=
      (keep i j k ij jk eq.symm).trans eq
    have sub : miss u⊆miss t := by
      rintro ⟨i,j,k⟩ mem; simp only [miss,Finset.mem_filter,Finset.mem_univ,true_and] at mem ⊢
      exact ⟨mem.1,mem.2.1,fun e => mem.2.2 (save _ _ _ mem.1 mem.2.1 e)⟩
    obtain ⟨i,j,k,_,ij,jk,kh,dis⟩:=distinguish u t l h vu vt ne
    let q : Fin (h+1) × Fin (h+1) × Fin (h+1) := (⟨i,by omega⟩,⟨j,by omega⟩,⟨k,by omega⟩)
    have old : leftPair t i j k≠leftPair v i j k := fun e => dis ((save _ _ _ ij jk e).trans e.symm)
    have fixed : leftPair u i j k=leftPair v i j k := by
      cases e : leftPair u i j k <;> cases f : leftPair t i j k <;>
        cases g : leftPair v i j k <;> grind
    have lost : q ∈ miss t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ij,jk,old⟩
    have found : q ∉ miss u := fun z => (Finset.mem_filter.mp z).2.2.2 fixed
    have down:=Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).mpr ⟨q,lost,found⟩)
    exact Relation.ReflTransGen.head ⟨step,vu,save⟩ (ih (miss u).card (by omega) u vu rfl)

end TripletTurn
