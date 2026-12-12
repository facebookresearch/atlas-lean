/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic

/-! # Endpoint-dependent tolls on accessible deterministic automata -/

@[expose] public section
namespace EndpointToll
open Finset

/-- **A signed charge accumulates once for each transition actually traversed.**
Charges may also represent the difference between two separate billing schemes.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
deterministic runs on words. Defined here. -/
def cost {A Q : Type*} (M : DFA A Q) (c : Q → A → Int) : Q → List A → Int
  | _,[] => 0 | q,a::w => c q a+cost M c (M.step q a) w

/-- **A failed edge compares its extended access word with the next state's access word.**
There is one test per state and input letter. The access words must actually reach the
states they represent for this test to certify a global property.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
deterministic evaluation. Defined here. -/
def failures {A Q : Type*} [Fintype A] [Fintype Q] (M : DFA A Q) (c : Q → A → Int)
    (w : Q → List A) := (univ : Finset (Q × A)).filter (fun (q,a) =>
      cost M c M.start (w q++[a])≠cost M c M.start (w (M.step q a)))

/-- **The finite access-word tests certify path independence and determine the unique potential.**
If all tests pass, every run from any state has charge equal to the endpoint potential
minus the initial potential. Normalizing the potential to zero at the automaton's start
makes it unique. Each failed test gives explicit words reaching the same state from the
start with different charges. No strong connectivity assumption is required.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
deterministic word actions. Proved here. -/
theorem criterion {A Q : Type*} [Fintype A] [Fintype Q] (M : DFA A Q) (c : Q → A → Int)
    (w : Q → List A) (access : ∀ q, M.eval (w q) = q) :
    let V := fun q => cost M c M.start (w q)
    let F := failures M c w
    (F=∅ ↔ ∀ u v,M.eval u=M.eval v → cost M c M.start u=cost M c M.start v) ∧
    (F=∅ → V M.start=0 ∧ (∀ q s,cost M c q s=V (M.evalFrom q s)-V q) ∧
      ∀ W : Q → Int,W M.start=0 → (∀ q a,c q a=W (M.step q a)-W q) → W=V) ∧
    ∀ z ∈ F,M.eval (w z.1++[z.2])=M.eval (w (M.step z.1 z.2)) ∧
      cost M c M.start (w z.1++[z.2])≠cost M c M.start (w (M.step z.1 z.2)) := by
  classical
  intro V F
  have append (q : Q) (s t : List A) : cost M c q (s++t)=
      cost M c q s+cost M c (M.evalFrom q s) t := by
    induction s generalizing q <;> simp_all [cost,DFA.evalFrom_cons,add_assoc]
  have same (q a) : M.eval (w q++[a])=M.eval (w (M.step q a)) := by
    rw [access]; change M.evalFrom M.start _=_; rw [DFA.evalFrom_append_singleton]
    exact congrArg (fun x => M.step x a) (access q)
  have lift (W : Q → Int) (h : ∀ q a,c q a=W (M.step q a)-W q) (q s) :
      cost M c q s=W (M.evalFrom q s)-W q := by
    induction s generalizing q with
    | nil => simp [cost]
    | cons a s ih => rw [cost,DFA.evalFrom_cons,ih,h]; omega
  have localLaw (empty : F=∅) (q a) : c q a=V (M.step q a)-V q := by
    have no : (q,a) ∉ F := by simp [empty]
    have eq : cost M c M.start (w q++[a])=V (M.step q a) := by simpa [F,failures,V] using no
    rw [append] at eq; change V q+(c (M.eval (w q)) a+0)=_ at eq; rw [access] at eq; omega
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro e u v same; rw [lift V (localLaw e),lift V (localLaw e)]
    exact congrArg (fun x => V x-V M.start) same
  · intro independent; apply eq_empty_iff_forall_notMem.mpr; rintro ⟨q,a⟩ mem
    exact (mem_filter.mp mem).2 (independent _ _ (same q a))
  · intro e; have L := lift V (localLaw e); have z := L M.start (w M.start)
    change V M.start=V (M.eval (w M.start))-V M.start at z; rw [access] at z
    refine ⟨by omega,L,?_⟩; intro W zero law; funext q; have h := lift W law M.start (w q)
    change V q=W (M.eval (w q))-W M.start at h; simpa [access,zero] using h.symm
  · intro z m; exact ⟨same ..,(mem_filter.mp m).2⟩

end EndpointToll
