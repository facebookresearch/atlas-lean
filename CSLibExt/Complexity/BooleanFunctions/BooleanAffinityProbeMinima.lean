/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-! # Input certificates for Boolean affinity -/

@[expose] public section
namespace AffineProbe
open Finset

/-- **A Boolean table is affine if it preserves the ternary XOR operation.**
This is the parallelogram identity, which allows either constant term.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificate complexity, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies Boolean input
tables. The tested property is local. Defined here. -/
def Affine {I : Type*} (f : (I → Bool) → Bool) := ∀ x y z : I → Bool,
  f (fun i => x i ^^ y i ^^ z i)=(f x ^^ f y ^^ f z)

/-- **A probe certificate forces the same affinity verdict on every compatible completion.**
Probe locations are cube points, not the coordinates within one point.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificate complexity, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines input certificates.
The table predicate is local. Defined here. -/
def Cert {I : Type*} (f : (I → Bool) → Bool) (S : Finset (I → Bool)) :=
  ∀ g : (I → Bool) → Bool,(∀ x ∈ S,g x=f x) → (Affine g ↔ Affine f)

/-- **Affine inputs require the whole table; nonaffine inputs have minimum certificate size four.**
Assume at least two distinct input axes. No positive certificate may omit a truth-table
entry: it belongs to a square whose other entries can be kept fixed. At a negative
input a violating square suffices, whereas every observation at at most three points
extends to some affine table. The four-query bound concerns the verification verdict,
not identification with an affine-table promise.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificate complexity, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives pointwise certificate
size. The affinity criterion is local. Proved here. -/
theorem costs {I : Type*} [Fintype I] [DecidableEq I] (a b : I) (ab : a ≠ b)
    (f : (I → Bool) → Bool) :
    (Affine f → ∀ S,Cert f S ↔ S=univ) ∧
    (∀ S : Finset (I → Bool),S.card ≤ 3 → ∃ g,Affine g ∧ ∀ x ∈ S,g x=f x) ∧
    (¬Affine f → IsLeast {k | ∃ S : Finset (I → Bool),Cert f S ∧ S.card=k} 4) := by
  classical
  let X := I → Bool
  have kon (v : Bool) : Affine (fun _ : X => v) := by intro x y z; cases v <;> rfl
  have bit (i : I) : Affine (fun x : X => x i) := fun _ _ _ => rfl
  have xor {g k : X → Bool} (hg : Affine g) (hk : Affine k) : Affine (fun x => g x ^^ k x) := by
    intro x y z; dsimp only; rw [hg,hk]; cases g x <;> cases g y <;> cases g z <;>
      cases k x <;> cases k y <;> cases k z <;> rfl
  have distinguish {x y : X} (ne : x≠y) : ∃ i,x i≠y i := by by_contra! h; exact ne (funext h)
  have marker (x y z : X) (l : x≠y) (r : x≠z) : ∃ g,Affine g ∧ g x=false ∧ g y=true ∧ g z=true := by
    obtain ⟨i,xy⟩ := distinguish l; obtain ⟨j,xz⟩ := distinguish r
    let p (i : I) (v : X) := v i ^^ x i
    have aff i : Affine (p i) := xor (bit i) (kon _)
    have f0 i : p i x=false := Bool.xor_self _
    have f1 {i} {v : X} (h : x i≠v i) : p i v=true := by
      dsimp [p]; cases l : x i <;> cases r : v i <;> simp_all
    by_cases zi : x i=z i
    · by_cases yj : x j=y j
      · refine ⟨fun u => p i u ^^ p j u,xor (aff i) (aff j),by simp [f0],?_,?_⟩
        · dsimp only; rw [f1 xy]; simp [p,←yj]
        · dsimp only; rw [f1 xz]; simp [p,←zi]
      · exact ⟨p j,aff j,f0 j,f1 yj,f1 xz⟩
    · exact ⟨p i,aff i,f0 i,f1 xy,f1 zi⟩
  have single (x y z : X) (diff : f x≠f y) (same : f y=f z) :
      ∃ g,Affine g ∧ g x=f x ∧ g y=f y ∧ g z=f z := by
    obtain ⟨g,h,u,v,w⟩ := marker x y z (fun e => diff (congrArg f e))
      (fun e => diff ((congrArg f e).trans same.symm))
    have neg : (!f x)=f y := by cases a : f x <;> cases b : f y <;> simp_all
    exact ⟨fun t => g t ^^ f x,xor h (kon _),by simp [u],by simp [v,neg],by simp [w,neg,same]⟩
  have triple (x y z : X) : ∃ g,Affine g ∧ g x=f x ∧ g y=f y ∧ g z=f z := by
    by_cases xy : f x=f y
    · by_cases yz : f y=f z
      · exact ⟨fun _ => f x,kon _,rfl,xy,xy.trans yz⟩
      · obtain ⟨g,h,l,m,r⟩ := single z x y (by grind) xy; exact ⟨g,h,m,r,l⟩
    · by_cases yz : f y=f z
      · exact single x y z xy yz
      · have xz : f x=f z := by cases a : f x <;> cases b : f y <;> cases c : f z <;> simp_all
        obtain ⟨g,h,l,m,r⟩ := single y x z (Ne.symm xy) xz; exact ⟨g,h,m,l,r⟩
  have extend (S : Finset X) (k : S.card ≤ 3) : ∃ g,Affine g ∧ ∀ x ∈ S,g x=f x := by
    by_cases three : S.card=3
    · obtain ⟨x,y,z,_,_,_,rfl⟩ := card_eq_three.mp three; obtain ⟨g,h,l,m,r⟩ := triple x y z
      exact ⟨g,h,by simp [l,m,r]⟩
    · by_cases two : S.card=2
      · obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp two; obtain ⟨g,h,l,r,_⟩ := triple x y y
        exact ⟨g,h,by simp [l,r]⟩
      · by_cases one : S.card=1
        · obtain ⟨x,rfl⟩ := card_eq_one.mp one; exact ⟨fun _ => f x,kon _,by simp⟩
        · have emp := card_eq_zero.mp (show S.card=0 by omega)
          exact ⟨fun _ => false,kon _,by simp [emp]⟩
  refine ⟨?_,extend,?_⟩
  · intro good S; constructor
    · intro cert; apply eq_univ_of_forall; intro x; by_contra miss
      let y (i : I) := if i=a then !(x i) else x i
      let z (i : I) := if i=b then !(x i) else x i
      let t (i : I) := x i ^^ y i ^^ z i
      have yx : y≠x := by intro e; have d := congrFun e a; simp [y] at d
      have zx : z≠x := by intro e; have d := congrFun e b; simp [z] at d
      have tx : t≠x := by intro e; have d := congrFun e a; cases h : x a <;> simp [t,y,z,ab,h] at d
      let g (u : X) := if u=x then !(f u) else f u
      have same (u) (m : u ∈ S) : g u=f u := by have ne : u≠x := fun e => miss (e ▸ m); simp [g,ne]
      have e := (cert g same).2 good x y z; change g t=(g x ^^ g y ^^ g z) at e
      simp only [g,ite_eq_right tx,eq_self,ite_true,ite_eq_right yx,ite_eq_right zx] at e
      have h : f t=(f x ^^ f y ^^ f z) := good x y z
      rw [h] at e; cases ex : f x <;> cases ey : f y <;> cases ez : f z <;> simp_all
    · rintro rfl g h; have e := funext (fun x => h x (mem_univ _)); rw [e]
  · intro bad; have lower {S : Finset X} (c : Cert f S) : 4 ≤ S.card := by
      by_contra! small; obtain ⟨g,h,s⟩ := extend S (by omega); exact bad ((c g s).1 h)
    dsimp only [Affine] at bad; push Not at bad; obtain ⟨x,y,z,e⟩ := bad
    let t := fun i => x i ^^ y i ^^ z i; let S : Finset X := {x,y,z,t}
    have c : Cert f S := by
      intro g same; constructor
      · intro hg; apply False.elim; apply e; have p := hg x y z
        change g t=(g x ^^ g y ^^ g z) at p
        simpa only [same t (by simp [S]),same x (by simp [S]),same y (by simp [S]),
          same z (by simp [S])] using p
      · intro h; exact (e (h x y z)).elim
    have hi : S.card ≤ 4 := (card_insert_le ..).trans (Nat.succ_le_succ card_le_three)
    refine ⟨⟨S,c,le_antisymm hi (lower c)⟩,?_⟩; rintro _ ⟨C,ok,rfl⟩; exact lower ok

end AffineProbe
