/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.TakeDrop
public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-! # Adjacent-leaf common-fork depths as a code for ordered parse shapes -/

@[expose] public section
namespace ForkGaps

/-- **An ordered full binary parse shape either terminates or forks into two subtrees.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
describes binary parse trees. Defined here. -/
inductive Shape where | leaf | fork (l r : Shape)
  deriving DecidableEq

/-- **The leaf population numbers the terminal positions from left to right.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the ordered yield. Defined here. -/
def tips : Shape → Nat | .leaf => 1 | .fork l r => tips l+tips r

/-- **The gap code lists the depth of the fork separating each successive pair of leaves.**
Here $d$ is the root's absolute depth. The root fork separates the last left leaf from
the first right leaf; entries inside either child refer to deeper forks.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the ordered binary shape. Defined here. -/
def gaps (d : Nat) : Shape → List Nat
  | .leaf => [] | .fork l r => gaps (d+1) l++d::gaps (d+1) r

/-- **The separating depth follows the two positions until their paths diverge.**
The query theorem uses two different in-range leaf indices in increasing order.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
ordered child positions. Defined here. -/
def forkAt (d : Nat) : Shape → Nat → Nat → Nat
  | .leaf,_,_ => d
  | .fork l r,i,j => if j<tips l then forkAt (d+1) l i j else if tips l ≤ i then
      forkAt (d+1) r (i-tips l) (j-tips l) else d

/-- **A candidate code decodes by splitting uniquely at its shallowest fork.**
All entries before the root delimiter must exceed the current depth, and both residual
pieces must decode one level deeper. Fuel bounds tree height, not the number of leaves.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered binary parse trees. Defined here. -/
def decode : Nat → Nat → List Nat → Option Shape
  | 0,_,_ => none | _+1,_,[] => some .leaf
  | n+1,d,x::xs =>
    let s := x::xs; let p := s.takeWhile (d<·); let rest := s.dropWhile (d<·)
    match rest with
    | [] => none | v::q => if v=d then do
        let l ← decode n (d+1) p; let r ← decode n (d+1) q; return .fork l r
      else none

/-- **The gap code recovers the shape and answers every two-leaf common-ancestor depth query.**
A tree with $n$ leaves has $n-1$ gap entries. It is the unique shape giving that code;
a list accepted by the decoder is an actual code. For any two distinct leaves, the depth
at which their paths separate equals the minimum of the intervening adjacent gap depths,
expressed by its lower bounds.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the full binary parse model. Proved here. -/
theorem lookup (t : Shape) (d : Nat) :
    (gaps d t).length+1=tips t ∧ (∀ u,gaps d u=gaps d t → u=t) ∧
    (∀ s n u,decode n d s=some u → gaps d u=s) ∧
    decode (tips t) d (gaps d t)=some t ∧ ∀ i j,i<j → j<tips t → ∀ h,
      h≤forkAt d t i j ↔ ∀ k,i ≤ k → k<j → h≤(gaps d t)[k]! := by
  have size (v : Shape) (e : Nat) : (gaps e v).length+1=tips v := by
    induction v generalizing e with
    | leaf => rfl
    | fork l r il ir => have hl := il (e+1); have hr := ir (e+1)
                        simp only [gaps,List.length_append,List.length_cons,tips]; omega
  have floor' (v : Shape) (e k : Nat) (m : k ∈ gaps e v) : e≤k := by
    induction v generalizing e with
    | leaf => simp [gaps] at m
    | fork l r il ir => simp only [gaps,List.mem_append,List.mem_cons] at m; rcases m with a|eq|b
                        · exact (Nat.le_succ e).trans (il _ a)
                        · omega
                        · exact (Nat.le_succ e).trans (ir _ b)
  have sound (f e : Nat) (s : List Nat) (u : Shape) (m : decode f e s=some u) : gaps e u=s := by
    induction f generalizing e s u with
    | zero => simp [decode] at m
    | succ f ih => cases s with
      | nil => simp [decode] at m; subst u; rfl
      | cons x s =>
        let z := x::s; let p := z.takeWhile (e<·); let q := z.dropWhile (e<·)
        have eq := List.takeWhile_append_dropWhile (p:=(fun a => decide (e<a))) (l:=z)
        change (match q with | [] => none | v::r => if v=e then do
          let l ← decode f (e+1) p
          let y ← decode f (e+1) r
          return Shape.fork l y else none)=_ at m
        change p++q=z at eq
        cases g : q with
        | nil => simp [g] at m
        | cons v r =>
          simp only [g] at m eq; by_cases ve : v=e; swap; · simp [ve] at m
          subst v; cases lm : decode f (e+1) p with
          | none => simp [lm] at m
          | some l => cases ym : decode f (e+1) r with
            | none => simp [lm,ym] at m
            | some y =>
              have root : Shape.fork l y=u := by simpa [lm,ym] using m
              subst u
              change gaps (e+1) l++e::gaps (e+1) y=z; rw [ih _ _ _ lm,ih _ _ _ ym,eq]
  have complete (v : Shape) (e f : Nat) (en : tips v≤f) : decode f e (gaps e v)=some v := by
    induction v generalizing e f with
    | leaf => cases f <;> simp_all [tips,gaps,decode]
    | fork l r il ir =>
      have ls := size l (e+1); have rs := size r (e+1); simp only [tips] at en
      cases f with
      | zero => omega
      | succ n =>
        let L := gaps (e+1) l; let R := gaps (e+1) r
        have high (a) (m : a ∈ L) : decide (e<a)=true := by have := floor' l (e+1) _ m; simp; omega
        have take : (L++e::R).takeWhile (e<·)=L := by rw [List.takeWhile_append_of_pos high]; simp
        have drop : (L++e::R).dropWhile (e<·)=e::R := by
          rw [List.dropWhile_append_of_pos high]; simp
        have rl := il (e+1) n (by omega); have rr := ir (e+1) n (by omega)
        change decode (n+1) e (L++e::R)=_; generalize z : L++e::R=v at *; cases v with
        | nil => simp at z
        | cons a s => simp only [decode,take,drop,ite_true,eq_self]; simp [L,R,rl,rr]
  refine ⟨size _ _,?_,fun s n u => sound n d s u,complete t d _ le_rfl,?_⟩
  · intro u eq; have a := size u d; have b := size t d; rw [eq] at a
    have c := complete u d (tips t) (by omega); rw [eq,complete t d _ le_rfl] at c; cases c; rfl
  · intro i j ij jt h; induction t generalizing d i j with
    | leaf => simp [tips] at jt; omega
    | fork l r il ir =>
      let L := gaps (d+1) l; let R := gaps (d+1) r; have sz := size l (d+1); have sr := size r (d+1)
      change L.length+1=tips l at sz; change R.length+1=tips r at sr; dsimp only [tips] at jt
      change _ ↔ ∀ k,i ≤ k → k<j → h≤(L++d::R)[k]!
      have first (k : Nat) (lt : k<L.length) : (L++d::R)[k]! = L[k]! := by
        simp only [List.getElem!_eq_getElem?_getD,List.getElem?_append_left lt]
      have latter (k : Nat) : (L++d::R)[tips l+k]! = R[k]! := by
        rw [←sz]; simp only [List.getElem!_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega),show L.length+1+k-L.length=k+1 by omega]
        rfl
      by_cases a : j<tips l
      · rw [forkAt,ite_eq_left a,il _ _ _ ij a]; constructor <;> intro z k ik kj
        · rw [first _ (by omega)]; exact z k ik kj
        · have v := z k ik kj; rw [first _ (by omega)] at v; exact v
      · by_cases b : tips l ≤ i
        · rw [forkAt,ite_eq_right a,ite_eq_left b,ir _ _ _ (by omega) (by omega)]; constructor
          · intro z k ik kj; have off := z (k-tips l) (by omega) (by omega)
            have e : k=tips l+(k-tips l) := by omega
            have z' := latter (k-tips l); rw [←e] at z'; rw [z']; exact off
          · intro z k ik kj; have v := z (tips l+k) (by omega) (by omega)
            rw [latter] at v; exact v
        · rw [forkAt,ite_eq_right a,ite_eq_right b]; constructor
          · intro hd k _ kj
            have bound : k<(L++d::R).length := by
              simp only [List.length_append,List.length_cons]; omega
            have mem : (L++d::R)[k]! ∈ L++d::R := by
              rw [getElem!_pos (L++d::R) k bound]; exact List.getElem_mem bound
            exact hd.trans (floor' (.fork l r) d _ mem)
          · intro z; have c := z L.length (by omega) (by omega)
            simpa only [List.getElem!_eq_getElem?_getD,List.getElem?_append_right le_rfl,
              Nat.sub_self,List.getElem?_cons_zero,Option.getD_some] using c

end ForkGaps
