/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Union
import Mathlib.Tactic

/-! # Uniform random words in a live partial deterministic machine -/

@[expose] public section
namespace LayerMenu
open Finset

/-- **A trace records the endpoint and the probability denominator of a generated word.**
The machine chooses uniformly from the enabled letters at its current state; the
initial empty word has denominator one.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
deterministic state transitions. The sampling law is local. Defined here. -/
inductive Trace {Q A : Type*} (menu : Q → Finset A) (step : Q → A → Q) (s : Q) :
    List A → Q → Nat → Prop where
  | start : Trace menu step s [] s 1
  | next {w q d} (a : A) : Trace menu step s w q d → a ∈ menu q →
      Trace menu step s (w++[a]) (step q a) (d*(menu q).card)

/-- **All length layers are uniform exactly when equal-clock state pairs have equal menu sizes.**
It suffices to test pairs reachable within the square of the state count. If the test
fails, two feasible words of the same length at most one more than that square have
different probabilities. No stopping horizon is supplied to the generator, and no
state is allowed to have an empty menu.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
deterministic runs. The finite sampling test is local. Proved here. -/
theorem layerTest {Q A : Type*} [Fintype Q]
    (menu : Q → Finset A) (step : Q → A → Q) (s : Q) (live : ∀ q, (menu q).Nonempty) :
    let T := Trace menu step s; let N := Fintype.card Q^2
    let flat := fun n => ∀ u v p q d e,T u p d → T v q e → u.length=n → v.length=n → d=e
    let test := ∀ u v p q d e,T u p d → T v q e → u.length=v.length → u.length ≤ N →
      (menu p).card=(menu q).card
    ((∀ n,flat n) ↔ test) ∧ (¬test → ∃ n ≤ N+1,¬flat n) := by
  classical
  intro T N flat test
  let pairs (n : Nat) := (univ : Finset (Q × Q)).filter (fun z =>
    ∃ u v d e,T u z.1 d ∧ T v z.2 e ∧ u.length=v.length ∧ u.length ≤ n)
  have mono (i j : Nat) (h : i ≤ j) : pairs i ⊆ pairs j := by
    intro z zm; obtain ⟨u,v,d,e,tu,tv,l,le⟩ := (mem_filter.mp zm).2
    exact mem_filter.mpr ⟨mem_univ _,u,v,d,e,tu,tv,l,le.trans h⟩
  obtain ⟨k,kn,stable⟩ : ∃ k ≤ N,pairs (k+1)=pairs k := by
    by_contra! grows
    have size (k) (lim : k ≤ N+1) : k ≤ (pairs k).card := by
      induction k with
      | zero => omega
      | succ k ih =>
        have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨mono k (k+1) (by omega),Ne.symm (grows k (by omega))⟩)
        have := ih (by omega); omega
    have a := size _ le_rfl; have b := card_le_univ (pairs (N+1))
    simp only [Fintype.card_prod,←pow_two] at b; omega
  have extend {p q a b} (m : (p,q) ∈ pairs k) (ap : a ∈ menu p) (bq : b ∈ menu q) :
      (step p a,step q b) ∈ pairs k := by
    obtain ⟨u,v,d,e,tu,tv,l,le⟩ := (mem_filter.mp m).2; rw [←stable]
    refine mem_filter.mpr ⟨mem_univ _,u++[a],v++[b],_,_,.next a tu ap,.next b tv bq,?_,?_⟩ <;>
      simp [l]; omega
  have reach {u v p q d e} (tu : T u p d) (tv : T v q e) (l : u.length=v.length) :
      (p,q) ∈ pairs k := by
    induction tu generalizing v q e with
    | start => cases tv with
      | start => exact mem_filter.mpr ⟨mem_univ _,[],[],1,1,.start,.start,rfl,Nat.zero_le _⟩
      | next => simp at l
    | next a _ am ih => cases tv with
      | start => simp at l
      | next b sub bm => exact extend (ih sub (by simpa using l)) am bm
  have pos {u p d} (h : T u p d) : 0 < d := by
    induction h with
    | start => decide
    | next a _ am ih => exact Nat.mul_pos ih (card_pos.mpr ⟨a,am⟩)
  have local' (h : ∀ n ≤ N+1,flat n) : test := by
    intro u v p q d e tu tv l lim; obtain ⟨a,am⟩ := live p; obtain ⟨b,bm⟩ := live q
    have eq := h u.length (by omega) _ _ _ _ _ _ tu tv rfl l.symm
    have eq' := h (u.length+1) (by omega) _ _ _ _ _ _ (.next a tu am) (.next b tv bm)
      (by simp) (by simp [l]); rw [←eq] at eq'; exact Nat.eq_of_mul_eq_mul_left (pos tu) eq'
  constructor
  · refine ⟨fun all' => local' (fun n _ => all' n),?_⟩; intro h n u v p q d e tu tv ul vl
    have eqLen : u.length=v.length := ul.trans vl.symm; clear ul vl n
    induction tu generalizing v q e with
    | start => cases tv with | start => rfl | next => simp at eqLen
    | next a sub am ih => cases tv with
      | start => simp at eqLen
      | next b sub' bm =>
        simp only [List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at eqLen
        have l := eqLen
        have m := mono _ _ kn (reach sub sub' l)
        obtain ⟨w,z,d,e,t1,t2,eq,le⟩ := (mem_filter.mp m).2
        rw [ih _ _ _ sub' l,h _ _ _ _ _ _ t1 t2 eq le]
  · intro fail; by_contra! all'; exact fail (local' all')

end LayerMenu
