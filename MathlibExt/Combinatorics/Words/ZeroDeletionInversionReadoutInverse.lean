/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-! # Inversion charges after indistinguishable zero deletions -/

@[expose] public section
namespace EraseInv

/-- **A zero contributes the number of earlier ones to the inversion bill.**
The incoming count also allows reading a suffix after a known prefix.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
indexed words. The per-zero accounting is local. Defined here. -/
def heights (m : Nat) : List Bool → List Nat
  | [] => [] | false::w => m::heights m w | true::w => heights (m+1) w

/-- **The deck keeps one shortened word per deleted zero, even when the results coincide.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
ordered word positions. The zero-deletion deck is local. Defined here. -/
def deck : List Bool → List (List Bool)
  | [] => [] | false::w => w::(deck w).map (false::·) | true::w => (deck w).map (true::·)

/-- **Unlabelled post-deletion inversion bills and the one count identify a binary word.**
At least two zeros must be present. Neither the original inversion bill nor the
sites of deletion are supplied. The sum of the readings is the original bill times
one fewer than the zero population. At a single zero even its position can be lost.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite binary words. The scalar deletion inverse is local. Proved here. -/
theorem identify (u v : List Bool) (ones : u.count true = v.count true) (two : 2 ≤ u.count false) :
    let read := fun w => (deck w).map (fun z => (heights 0 z).sum)
    (read u).sum=(u.count false-1)*(heights 0 u).sum ∧ ((read u).Perm (read v) ↔ u=v) ∧
      read [true,false]=read [false,true] := by
  intro read
  have info m w : (heights m w).length=w.count false ∧ (∀ x ∈ heights m w,m≤x) ∧
      (heights m w).Pairwise (· ≤ ·) := by
    induction w generalizing m with
    | nil => simp [heights]
    | cons b w ih => cases b with
      | false => simpa [heights,List.pairwise_cons,(ih m).1,(ih m).2.2] using (ih m).2.1
      | true => obtain ⟨sz,bd,ord⟩ := ih (m+1); simpa [heights] using
                  And.intro sz (And.intro (fun x h => (Nat.le_succ m).trans (bd x h)) ord)
  have decode (w y : List Bool) m (o : w.count true=y.count true)
      (eq : heights m w=heights m y) : w=y := by
    have no {a : Nat} {l : List Bool} : a ∉ heights (a+1) l := fun h => by
      have e := (info (a+1) l).2.1 a h; omega
    have counts (z : List Bool) : z.count true+z.count false=z.length := by
      induction z with | nil => rfl | cons b z ih => cases b <;> simp_all <;> omega
    have len : w.length=y.length := by
      have e := congrArg List.length eq; rw [(info ..).1,(info ..).1] at e
      have a := counts w; have b := counts y; omega
    induction w generalizing y m with
    | nil => simpa using len.symm
    | cons a w ih => cases y with
      | nil => simp at len
      | cons b y => cases a <;> cases b <;> dsimp only [heights] at eq
                    · congr 1
                      exact ih _ _ (by simpa using o) (List.cons.inj eq).2 (by simpa using len)
                    · exact (no (a:=m) (l:=y) (eq ▸ List.mem_cons_self)).elim
                    · exact (no (a:=m) (l:=w) (eq.symm ▸ List.mem_cons_self)).elim
                    · congr 1; exact ih _ _ (by simpa using o) eq (by simpa using len)
  have sumBound {l : List Nat} {x : Nat} (m : x ∈ l) : x≤l.sum := List.single_le_sum
    (fun y _ => Nat.zero_le y) x m
  have readings m w : (deck w).map (fun z => (heights m z).sum)=
      (heights m w).map (fun x => (heights m w).sum-x) := by
    induction w generalizing m with
    | nil => rfl
    | cons b w ih => cases b with
      | true => simpa [heights,deck,List.map_map,Function.comp_def] using ih (m+1)
      | false =>
        simp only [heights,deck,List.map_cons,List.sum_cons,List.map_map,Function.comp_def]
        congr 1; · omega
        calc _ = ((deck w).map (fun z => (heights m z).sum)).map (m+·) := by
                     simp [List.map_map,Function.comp_def]
             _ = _ := by rw [ih,List.map_map]; apply List.map_congr_left; intro x xm
                         dsimp; have := sumBound xm; omega
  have total (l : List Nat) T (bound : ∀ x ∈ l,x≤T) :
      (l.map (T-·)).sum+l.sum=l.length*T := by
    induction l with
    | nil => simp
    | cons a l ih => have ha := bound a (by simp); have h := ih (fun x m => bound x (by simp [m]))
                     simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]; omega
  have bill w (nz : 0<w.count false) : (read w).sum=(w.count false-1)*(heights 0 w).sum := by
    dsimp only [read]; rw [readings]; have h := total (heights 0 w) _ (fun _ m => sumBound m)
    rw [(info ..).1] at h; have e : w.count false=w.count false-1+1 := by omega
    conv at h => rhs; rw [e,Nat.succ_mul]
    omega
  refine ⟨bill u (by omega),⟨?_,fun eq => eq ▸ List.Perm.refl _⟩,rfl⟩
  intro h; have hlen := h.length_eq; change ((deck u).map _).length=((deck v).map _).length at hlen
  rw [readings,readings,List.length_map,List.length_map,(info ..).1,(info ..).1] at hlen
  have eql := h.sum_eq; rw [bill u (by omega),bill v (by omega),←hlen] at eql
  have eqT := Nat.eq_of_mul_eq_mul_left (by omega : 0<u.count false-1) eql
  change ((deck u).map _).Perm ((deck v).map _) at h; rw [readings,readings,←eqT] at h
  let T := (heights 0 u).sum
  have undo (l : List Nat) (bd : ∀ x ∈ l,x≤T) : ((l.map (T-·)).map (T-·))=l := by
    rw [List.map_map]; refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
    intro x m; dsimp; have := bd x m; omega
  have perm := h.map (T-·); rw [undo _ (fun _ m => sumBound m),
    undo _ (fun x m => (sumBound m).trans eqT.ge)] at perm
  exact decode _ _ 0 ones (List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
    (info 0 u).2.2 (info 0 v).2.2 perm)

end EraseInv
