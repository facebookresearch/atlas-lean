/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic

/-! # Stable successor readout under row and column backgrounds -/

@[expose] public section
namespace BoostRow

/-- **A designated successor receives a positive boost on top of two arbitrary offsets.**
One offset depends only on the start and the other only on the destination.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
deterministic successor states. The score table is local. Defined here. -/
def score {I J : Type*} [DecidableEq J] (f : I → J) (a : I → ℚ) (b : J → ℚ) (s : I → ℚ) i j :=
  a i+b j+if f i=j then s i else 0

/-- **Changing an arrow at error below a quarter boost forces a common switch in every row.**
Compare two tables with completely different unknown row and column offsets.
If every boost exceeds four times their entrywise discrepancy, the successor
maps agree or both are constant maps to different destinations. In the latter
case each bank's boosts vary by at most four times that discrepancy. Thus
heterogeneity of either the destinations or the boosts can rule out an alias.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
state transitions. The uniform margin and exceptional fits are local. Proved here. -/
theorem margin {I J : Type*} [DecidableEq J] (third : ∀ x y : J, ∃ z, z≠x ∧ z≠y)
    (f F : I → J) (a A : I → ℚ) (b B : J → ℚ) (s S : I → ℚ) (e : ℚ) (ep : 0 ≤ e)
    (strong : ∀ i, 4*e < s i ∧ 4*e < S i)
    (close : ∀ i j, |score f a b s i j-score F A B S i j| ≤ e) :
    f=F ∨ ∃ x y : J,x≠y ∧ (∀ i,f i=x ∧ F i=y) ∧
      ∀ i k,|s i-s k|≤4*e ∧ |S i-S k|≤4*e := by
  by_cases fit : f=F; · exact Or.inl fit
  obtain ⟨i,ne⟩ : ∃ i,f i≠F i := by_contra (by push Not; exact fun h => fit (funext h))
  let D:=fun j => B j-b j
  have pair r j k : |((if f r=j then s r else 0)-(if F r=j then S r else 0))-
      ((if f r=k then s r else 0)-(if F r=k then S r else 0))-(D j-D k)|≤2*e := by
    have h:=abs_le.mp (close r j); have l:=abs_le.mp (close r k); dsimp [score,D] at *
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have peak r (n : f r≠F r) j (m : j≠f r) : D j+2*e<D (f r) := by
    have h:=abs_le.mp (pair r (f r) j)
    simp [n.symm,m.symm] at h; split_ifs at h <;> linarith [(strong r).1,(strong r).2]
  have low r (n : f r≠F r) j (m : j≠F r) : D (F r)+2*e<D j := by
    have h:=abs_le.mp (pair r j (F r))
    simp [n,m.symm] at h; split_ifs at h <;> linarith [(strong r).1,(strong r).2]
  obtain ⟨z,zx,zy⟩:=third (f i) (F i)
  have all r : f r=f i ∧ F r=F i := by
    by_cases nr : f r=F r
    · exfalso; have band u v (hu : u≠f r) (hv : v≠f r) : |D u-D v|≤2*e := by
        simpa [nr ▸ hu.symm,nr ▸ hv.symm,hu.symm,hv.symm,abs_sub_comm] using pair r u v
      by_cases x : f r=f i
      · have c:=band z (F i) (x ▸ zx) (x ▸ ne.symm)
        have m:=low i ne z zy; have :=abs_le.mp c; linarith
      by_cases y : f r=F i
      · have c:=band (f i) z (y ▸ ne) (y ▸ zy); have m:=peak i ne z zx; have :=abs_le.mp c; linarith
      have c:=band (f i) (F i) (Ne.symm x) (Ne.symm y); have :=peak i ne (F i) ne.symm
      have :=abs_le.mp c; linarith
    · constructor
      · by_contra! m; have h:=peak i ne _ m; have l:=peak r nr _ m.symm; linarith
      · by_contra! m; have h:=low i ne _ m; have l:=low r nr _ m.symm; linarith
  refine Or.inr ⟨_,_,ne,all,?_⟩; intro r k
  have upper u : |s u-(D (f i)-D z)|≤2*e := by
    simpa [(all u).1,(all u).2,ne.symm,zx.symm,zy.symm] using pair u (f i) z
  have lower u : |S u-(D z-D (F i))|≤2*e := by
    simpa [(all u).1,(all u).2,ne,zx.symm,zy.symm] using pair u z (F i)
  have ur:=abs_le.mp (upper r); have uk:=abs_le.mp (upper k)
  have lr:=abs_le.mp (lower r); have lk:=abs_le.mp (lower k)
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

/-- **The quarter-boost boundary permits a genuine heterogeneous transition alias.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies named states. The attaining pair of score tables is local. Proved here. -/
theorem sharp : ∃ f F : Bool → Fin 3, ∃ a A : Bool → ℚ,∃ b B : Fin 3 → ℚ,∃ s S : Bool → ℚ,
    f false≠f true ∧ f≠F ∧ (∀ i,1≤s i ∧ 1≤S i) ∧
    ∀ i j,|score f a b s i j-score F A B S i j|≤1/4 := by
  refine ⟨(fun i => if i then 1 else 0),(fun _ => 1),(fun _ => 0),
    (fun i => if i then -(1/4) else 1/4),(fun _ => 0),![1/2,-1,0],(fun _ => 1),
    (fun i => if i then 2 else 1),by decide,?_,?_,?_⟩
  · intro h; have :=congrFun h false; contradiction
  · intro i; cases i <;> norm_num
  · intro i j; cases i <;> fin_cases j <;> norm_num [score,abs_of_nonpos]

/-- **Exactly which positive-boost successor maps can have identical scores?**
Offsets may be refitted separately in the two representations. Equal successor
maps do not automatically hide different boosts: with a third destination their
magnitudes must agree unless all rows use the same destination. With a common
constant destination, only a constant shift of the boosts can be hidden. For
a switch between two different constant destinations, both boost lists must
separately be constant. No other switch survives.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
designated successors. The equal-score classification is local. Proved here. -/
theorem exactFits {I J : Type*} [Nonempty I] [DecidableEq J]
    (third : ∀ x y : J, ∃ z, z ≠ x ∧ z ≠ y) (f F : I → J) (s S : I → ℚ)
    (pos : ∀ i, 0 < s i ∧ 0 < S i) :
    (∃ a A : I → ℚ, ∃ b B : J → ℚ, ∀ i j, score f a b s i j = score F A B S i j) ↔
      (f = F ∧ ((∀ i, s i = S i) ∨ ∃ x c, ∀ i, f i = x ∧ s i-S i = c)) ∨
        ∃ x y u v, x ≠ y ∧ ∀ i, f i = x ∧ F i = y ∧ s i = u ∧ S i = v := by
  classical
  inhabit I; let o : I:=default
  constructor
  · rintro ⟨a,A,b,B,match'⟩
    have clean:=margin third f F a A b B s S 0 (by norm_num) (by simpa using pos)
      (fun i j => by simp [match' i j])
    rcases clean with rfl|⟨x,y,ne,common,const⟩
    · left; refine ⟨rfl,?_⟩
      have info i j k :
          (if f i=j then s i-S i else 0)-(if f i=k then s i-S i else 0)=
          (B j-b j)-(B k-b k) := by
        have h:=match' i j; have l:=match' i k; simp only [score] at h l
        split_ifs at * <;> linarith
      by_cases same : ∀ i,f i=f o
      · obtain ⟨z,off,_⟩:=third (f o) (f o); right; refine ⟨f o,(B (f o)-b (f o))-(B z-b z),?_⟩
        intro i; exact ⟨same i,by simpa [same i,off.symm] using info i (f o) z⟩
      · left; intro i
        obtain ⟨k,ne⟩ : ∃ k,f k≠f i := by
          by_contra! all; exact same (fun j => (all j).trans (all o).symm)
        obtain ⟨z,zi,zk⟩:=third (f i) (f k)
        have h:=info i (f i) z; have l:=info k (f i) z
        simp [zi.symm,zk.symm,ne] at h l; linarith
    · right; refine ⟨x,y,s o,S o,ne,?_⟩; intro i
      have h:=const i o; obtain ⟨u,v⟩:=h
      exact ⟨(common i).1,(common i).2,by linarith [(abs_le.mp u).1,(abs_le.mp u).2],
        by linarith [(abs_le.mp v).1,(abs_le.mp v).2]⟩
  · rintro (⟨rfl,h|⟨x,c,h⟩⟩|⟨x,y,u,v,ne,h⟩)
    · exact ⟨0,0,0,0,fun i j => by simp [score,h i]⟩
    · refine ⟨0,0,0,(fun j => if x=j then c else 0),?_⟩; intro i j
      simp [score,(h i).1]; split_ifs <;> linarith [(h i).2]
    · refine ⟨0,0,0,(fun j => (if x=j then u else 0)-(if y=j then v else 0)),?_⟩; intro i j
      obtain ⟨one,two,three,four⟩:=h i; simp [score,one,two,three,four]

end BoostRow
