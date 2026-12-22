/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! # Embeddings in a periodic host: forced wraps and spare copies -/

@[expose] public section
namespace WrapSlack
open Finset

/-- **A weak descent between neighboring block addresses requires a fresh copy.**
Repeated equal addresses cannot be used twice in one strictly increasing embedding.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies subsequences. Defined here. -/
def wrap {b k : Nat} (r : Fin (k + 1) → Fin b) (i : Fin k) : Nat :=
  if r i.castSucc<r i.succ then 0 else 1

/-- **The copy used for each target occurrence includes its compulsory and optional delays.**
The delay at index zero is the number of skipped initial copies. Each later delay
counts copies skipped beyond the minimum allowed by the adjacent addresses.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
order-preserving subsequences. Defined here. -/
def schedule {b k : Nat} (r : Fin (k + 1) → Fin b) (gap : Fin (k + 1) → Nat) (t : Fin (k + 1)) :=
  gap 0+Fin.partialSum (fun i => wrap r i+gap i.succ) t

/-- **Every periodic embedding has one delay vector, and the minimum copy count is exact.**
A nonempty target of length $k+1$ is embedded into copies of a block of length $b$.
Fix any matching address for each target symbol. Unwrapped addresses must strictly
increase. Every legal sequence of copy indices is uniquely its initial delay and the
extra delays on the $k$ gaps. A finite copy limit $m$ is feasible exactly when some
matching address trace needs at most $m$ copies: one plus the number of weak descents.
Both skipped initial copies and repeated symbols within a block are allowed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
the word-subsequence setting. Proved here. -/
theorem copies {A : Type*} {b k : Nat} (block : Fin b → A) (word : Fin (k + 1) → A) (m : Nat) :
    let match' := fun r : Fin (k + 1) → Fin b => ∀ i,block (r i)=word i
    let legal := fun (r : Fin (k + 1) → Fin b) (c : Fin (k + 1) → Nat) =>
      StrictMono (fun i => b*c i+(r i).val)
    (∀ r c,legal r c ↔ ∃! gap,schedule r gap=c) ∧
    ((∃ r c,match' r ∧ legal r c ∧ ∀ i,c i<m) ↔
      ∃ r,match' r ∧ 1+(∑ i,wrap r i)≤m) := by
  intro match' legal
  have step (r : Fin (k + 1) → Fin b) (c : Fin (k + 1) → Nat) : legal r c ↔
      ∀ i : Fin k,c i.castSucc+wrap r i≤c i.succ := by
    rw [show legal r c ↔ _ from Fin.strictMono_iff_lt_succ]; apply forall_congr'; intro i
    have l := (r i.castSucc).isLt; have h := (r i.succ).isLt
    by_cases same : c i.castSucc=c i.succ
    · rw [same]; simp [wrap]
    · rcases lt_or_gt_of_ne same with inc|dec
      · have z := Nat.mul_le_mul_left b (show c i.castSucc+1≤c i.succ by omega)
        rw [Nat.mul_add,Nat.mul_one] at z; simp only [wrap]; split_ifs <;> omega
      · have z := Nat.mul_le_mul_left b (show c i.succ+1≤c i.castSucc by omega)
        rw [Nat.mul_add,Nat.mul_one] at z; simp only [wrap]; split_ifs <;> omega
  have start (r) (g : Fin (k + 1) → Nat) : schedule (b:=b) r g 0=g 0 := by simp [schedule]
  have jump (r) (g : Fin (k + 1) → Nat) (i : Fin k) :
      schedule (b:=b) r g i.succ=schedule r g i.castSucc+wrap r i+g i.succ := by
    rw [schedule,Fin.partialSum_succ]; dsimp [schedule]; omega
  have gen (r) (g : Fin (k + 1) → Nat) : legal r (schedule (b:=b) r g) :=
    (step ..).2 (fun i => by rw [jump]; omega)
  have rep (r c) : legal r c ↔ ∃! g,schedule r g=c := by
    constructor
    · intro ok; have st := (step ..).1 ok
      let gap : Fin (k + 1) → Nat := Fin.cases (c 0) (fun i => c i.succ-(c i.castSucc+wrap r i))
      have eq : schedule r gap=c := by
        funext i; induction i using Fin.induction with
        | zero => rw [start]; rfl
        | succ i ih => rw [jump,ih]; have le := st i; simp [gap]; omega
      refine ⟨gap,eq,?_⟩; intro g hg; funext i; cases i using Fin.cases with
      | zero => change g 0=c 0; rw [←start r g,hg]
      | succ i => have e := jump r g i; rw [hg] at e; simp [gap]; omega
    · rintro ⟨g,rfl,_⟩; exact gen r g
  have endCost (r : Fin (k + 1) → Fin b) (g : Fin (k + 1) → Nat) :
      schedule r g (Fin.last k)=g 0+(∑ i,wrap r i)+(∑ i : Fin k,g i.succ) := by
    let z := List.ofFn (fun i => wrap r i+g i.succ)
    have lz : z.length=k := List.length_ofFn
    have tk : z.take k=z := by rw [←lz,List.take_length]
    change g 0+(z.take k).sum=_; rw [tk]; simp [z,Fin.sum_ofFn,sum_add_distrib,add_assoc]
  refine ⟨rep,?_⟩; constructor
  · rintro ⟨r,c,ma,ok,cap⟩; obtain ⟨g,rfl,_⟩ := (rep ..).1 ok
    exact ⟨r,ma,by have le := cap (Fin.last k); rw [endCost] at le; omega⟩
  · rintro ⟨r,ma,cap⟩; let c := schedule r (fun _ => 0); have ok := gen r (fun _ => 0)
    refine ⟨r,c,ma,ok,?_⟩; intro i
    have mono : Monotone c := Fin.monotone_iff_le_succ.mpr
      (fun j => by dsimp only [c]; rw [jump]; omega)
    have le := mono (Fin.le_last i); have e := endCost r (fun _ => 0); simp at e
    change c i<m; change c i≤schedule r (fun _ => 0) (Fin.last k) at le; omega

end WrapSlack
