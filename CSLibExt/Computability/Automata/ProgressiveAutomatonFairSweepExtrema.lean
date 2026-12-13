/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Fair sweeps of progressive letters on a finite chain -/

@[expose] public section
namespace SweepChain
open Finset

/-- **A state is attainable in one more sweep by running any allowed complete word.**
The empty schedule retains its specified starting state.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic state transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic transitions. The sweep schedule is local. Defined here. -/
def Reaches {A : Type*} {n : Nat} (d : Fin (n + 1) → A → Fin (n + 1)) (M : Finset (List A))
    (x : Fin (n + 1)) : Nat → Fin (n + 1) → Prop
  | 0,y => y=x | k+1,y => ∃ z,Reaches d M x k z ∧ ∃ w ∈ M,w.foldl d z=y

/-- **Attainable sweep extrema coalesce at the least joint fixed point above the start.**
All letters preserve order and are extensive. The allowed words form a nonempty set, and each
contains every letter.
The least and greatest one-sweep choices can be iterated to obtain the exact extrema
for each number of sweeps. By the chain height every schedule finishes. At an earlier
horizon universal completion holds exactly when the lower extreme has arrived.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic state transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
finite-state runs. The exact envelopes and completion test are local. Proved here. -/
theorem extrema {A : Type*} {n : Nat} (d : Fin (n + 1) → A → Fin (n + 1)) (M : Finset (List A))
    (ne : M.Nonempty) (fair : ∀ w ∈ M, ∀ a, a ∈ w) (up : ∀ x a, x ≤ d x a)
    (mono : ∀ a, Monotone (fun x => d x a)) (x : Fin (n + 1)) :
    let low := fun z => M.inf' ne (fun w => w.foldl d z)
    let high := fun z => M.sup' ne (fun w => w.foldl d z)
    let fixed := fun z => ∀ a,d z a=z
    ∃ c,IsLeast {z | x ≤ z ∧ fixed z} c ∧ ∀ k,
      IsLeast {y | Reaches d M x k y} (low^[k] x) ∧
      IsGreatest {y | Reaches d M x k y} (high^[k] x) ∧
      ((∀ y,Reaches d M x k y → y=c) ↔ low^[k] x=c) ∧ (n ≤ k → low^[k] x=c) := by
  intro low high fixed
  have weak (w : List A) z : z ≤ w.foldl d z := by
    induction w generalizing z with | nil => rfl | cons a w ih => exact (up z a).trans (ih _)
  have order (w : List A) : Monotone (fun z => w.foldl d z) := by
    induction w with | nil => exact monotone_id | cons a w ih => exact ih.comp (mono a)
  have stays {z} (h : fixed z) (w : List A) : w.foldl d z=z := by
    induction w with | nil => rfl | cons a w ih => simp only [List.foldl_cons,h a,ih]
  have stops (w : List A) z (eq : w.foldl d z=z) : ∀ a ∈ w,d z a=z := by
    induction w generalizing z with
    | nil => simp
    | cons a w ih =>
      change w.foldl d (d z a)=z at eq
      have za : d z a=z := le_antisymm ((weak w _).trans_eq eq) (up z a)
      rw [za] at eq; intro b bm; rcases List.mem_cons.mp bm with rfl|m
      · exact za
      · exact ih z eq b m
  have one z : ∃ w ∈ M,low z=w.foldl d z := exists_mem_eq_inf' ne _
  have oneH z : ∃ w ∈ M,high z=w.foldl d z := exists_mem_eq_sup' ne _
  have grow z : z ≤ low z := Finset.le_inf' ne _ (fun w _ => weak w z)
  have stable {z} (e : low z=z) : fixed z := by
    obtain ⟨w,m,step⟩ := one z; exact fun a => stops w z (step.symm.trans e) a (fair w m a)
  have extrem k : IsLeast {y | Reaches d M x k y} (low^[k] x) ∧
      IsGreatest {y | Reaches d M x k y} (high^[k] x) := by
    induction k with
    | zero => exact ⟨⟨rfl,fun y (h : y=x) => h.ge⟩,⟨rfl,fun y (h : y=x) => h.le⟩⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      obtain ⟨w,m,e⟩ := one (low^[k] x); obtain ⟨v,q,f⟩ := oneH (high^[k] x)
      refine ⟨⟨⟨_,ih.1.1,w,m,e.symm⟩,?_⟩,⟨⟨_,ih.2.1,v,q,f.symm⟩,?_⟩⟩
      · rintro y ⟨z,h,w,m,rfl⟩
        exact (Finset.inf'_le (fun v : List A => v.foldl d (low^[k] x)) m).trans
          (order w (ih.1.2 h))
      · rintro y ⟨z,h,w,m,rfl⟩
        exact (order w (ih.2.2 h)).trans
          (Finset.le_sup' (fun v : List A => v.foldl d (high^[k] x)) m)
  let c := low^[n] x
  have forward k : x ≤ low^[k] x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (grow _)
  have limit k : fixed (low^[k] x) ∨ k ≤ ((low^[k] x : Fin (n + 1)) : Nat) := by
    induction k with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ k ih =>
      rw [Function.iterate_succ_apply']; let z := low^[k] x
      by_cases eq : low z=z
      · left; change fixed (low z); rw [eq]; exact stable eq
      · have strict := lt_of_le_of_ne (grow z) (Ne.symm eq)
        have nz : ¬fixed z := fun h => eq (by obtain ⟨w,m,t⟩ := one z; exact t.trans (stays h w))
        have k0 := ih.resolve_left nz; right; change k+1 ≤ (low z).val; omega
  have fc : fixed c := by
    rcases limit n with f|big
    · exact f
    · apply stable; apply le_antisymm
      · have a := (low c).isLt; change n ≤ c.val at big; omega
      · exact grow c
  have below {z} (h : fixed z) (xz : x ≤ z) k y (m : Reaches d M x k y) : y ≤ z := by
    induction k generalizing y with
    | zero => exact (show y=x from m) ▸ xz
    | succ k ih => obtain ⟨p,pm,w,_,rfl⟩ := m; exact (order w (ih _ pm)).trans_eq (stays h w)
  refine ⟨c,⟨⟨forward _,fc⟩,fun z m => below m.2 m.1 n c (extrem n).1.1⟩,?_⟩
  intro k; refine ⟨(extrem k).1,(extrem k).2,⟨fun h => h _ (extrem k).1.1,?_⟩,?_⟩
  · intro hit y m; exact le_antisymm (below fc (forward _) k y m) (hit ▸ (extrem k).1.2 m)
  · intro kn; obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le kn
    clear kn
    induction j with
    | zero => rfl
    | succ j ih =>
      change low^[(n+j)+1] x=c
      rw [Function.iterate_succ_apply',ih]; obtain ⟨w,_,e⟩ := one c
      exact e.trans (stays fc w)

end SweepChain
