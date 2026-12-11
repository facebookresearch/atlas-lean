/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Substitution of adaptive Boolean-query procedures -/

@[expose] public section
namespace OracleInlining

/-- **Finite procedure with adaptive binary answers.**
A leaf returns its value. An internal node asks its key and branches to the false or true
continuation. Repeated keys and early termination are allowed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 2 exercises, Exercise 12, p. 63,
<https://theory.cs.princeton.edu/complexity/book.pdf>. These trees represent bounded oracle
interactions in the exercise. -/
inductive Tree (K V : Type*) where
  | done (v : V) | ask (k : K) (no yes : Tree K V)
  deriving Repr

/-- **Run a procedure and return its ordered query transcript and output.**
The oracle is a deterministic Boolean-valued function of keys. Every query on the chosen
path appears once at its actual position; calls on unchosen branches do not appear.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 2 exercises, Exercise 12, p. 63,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This finite execution semantics makes
the adaptive substitution precise. -/
def run {K V} (a : K → Bool) : Tree K V → List K × V
  | .done v => ([],v)
  | .ask k n y => let r := if a k then run a y else run a n; (k::r.1,r.2)

private def bind {K U V} : Tree K U → (U → Tree K V) → Tree K V
  | .done v,f => f v
  | .ask k n y,f => .ask k (bind n f) (bind y f)

/-- **Inline the algorithm for each outer oracle key.**
At a query, install the inner tree for that key and attach its two result continuations.
This is substitution of adaptive procedures, not parallel evaluation of both branches.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 2 exercises, Exercise 12, p. 63,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The construction implements composition
of the oracle interactions from the exercise. -/
@[no_expose] def inlineTree {A B V} (sub : A → Tree B Bool) : Tree A V → Tree B V
  | .done v => .done v
  | .ask k n y => bind (sub k) fun ans => if ans then inlineTree sub y else inlineTree sub n

private theorem graft {K U V} (a : K → Bool) (t : Tree K U) (f : U → Tree K V) :
    run a (bind t f) = ((run a t).1 ++ (run a (f (run a t).2)).1,(run a (f (run a t).2)).2) := by
  induction t with
  | done v => rfl
  | ask k n y hn hy => cases e : a k <;> simp [bind,run,e,hn,hy]

/-- **Inlining concatenates exactly the primitive query lists on the actual outer path.**
Given an inner procedure for each outer key and a primitive oracle, the flattened run
returns the outer answer obtained from the simulated oracle. Its transcript concatenates
the inner transcripts in outer-query order. If each invoked inner run has at most $b$
queries, the flattened transcript length is at most $b$ times the number of outer queries.
There is no charge for branches not taken and no bound on intermediate tree size here.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 2 exercises, Exercise 12, p. 63,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This proves the finite query portion of
transitivity, with exact path accounting. -/
theorem composition {A B V : Type*} (a : B → Bool) (sub : A → Tree B Bool) (t : Tree A V) :
    let simulated := fun k => (run a (sub k)).2
    let outer := run simulated t
    run a (inlineTree sub t) = (outer.1.flatMap (fun k => (run a (sub k)).1),outer.2) ∧
    ∀ b, (∀ k ∈ outer.1, (run a (sub k)).1.length ≤ b) →
      (run a (inlineTree sub t)).1.length ≤ outer.1.length*b := by
  intro simulated outer
  have eq (z : Tree A V) : run a (inlineTree sub z) =
      ((run simulated z).1.flatMap (fun k => (run a (sub k)).1),(run simulated z).2) := by
    induction z with
    | done v => rfl
    | ask k n y hn hy =>
      have same : (run a (sub k)).2 = simulated k := rfl
      cases e : simulated k <;> simp [inlineTree,graft,run,same,e,hn,hy]
  refine ⟨eq t,?_⟩; intro b bound
  have length (l : List A) (h : ∀ k ∈ l, (run a (sub k)).1.length ≤ b) :
      (l.flatMap fun k => (run a (sub k)).1).length ≤ l.length*b := by
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
                     have := h x (by simp); have := ih (fun k hk => h k (by simp [hk])); omega
  rw [eq]; exact length _ bound

end OracleInlining
