/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Read-once path normalization for adaptive fixed-oracle queries -/

@[expose] public section
namespace OracleCache

/-- **A finite interrogation tree returns a value or branches on the answer to a key.**
The same key may label several nodes on a path.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §3.5, oracle-machine semantics and Definition 3.6, p. 70,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This models the query and reply part of
deterministic oracle access. -/
inductive Tree (K V : Type*) where
  | done (value : V) | ask (key : K) (no yes : Tree K V)

/-- **Execute a tree and record every query on its selected branch.**
The trace keeps duplicates, allowing comparison with a compiler that avoids repeated calls.
Each node `ask k n y` is answered by `O k`, so repeated occurrences of a key on the selected
branch get the same answer.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §3.5, oracle-machine semantics and Definition 3.6, p. 70,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source's oracle semantics supplies
one Boolean membership answer per invocation. -/
def run {K V : Type*} (O : K → Bool) : Tree K V → List K × V
  | .done v => ([],v)
  | .ask k n y => let (w,v) := if O k then run O y else run O n; (k::w,v)

/-- **Specialize a query tree to a partial table of known answers.**
At a known key only the matching branch is retained. For a fresh key keep the query but
compile its two branches under their respective enlarged tables. This may rearrange the
representation but does not assume any distribution on the answers.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §3.5, oracle-machine semantics and Definition 3.6, p. 70,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The cited passage gives the oracle
semantics this construction runs over; it does not define the construction itself. -/
def specialize {K V : Type*} [DecidableEq K] : Tree K V → (K → Option Bool) → Tree K V
  | .done v,_ => .done v
  | .ask k n y,h => match h k with
    | some b => if b then specialize y h else specialize n h
    | none => .ask k (specialize n (Function.update h k (some false)))
        (specialize y (Function.update h k (some true)))

/-- **Discard known queries and keep only the first occurrence of each remaining key.**
This operation preserves the order of distinct fresh calls in the original transcript.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §3.5, oracle-machine semantics and Definition 3.6, p. 70,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The cited passage gives the oracle
semantics this filter is used with; it does not define the filter itself. The filter describes
exactly the trace retained by the specialization procedure. -/
def fresh {K : Type*} [DecidableEq K] (seen : K → Bool) : List K → List K
  | [] => [] | k::s => if seen k then fresh seen s else k::fresh (Function.update seen k true) s

/-- **Specialization yields the original result with exactly the first fresh queries.**
An oracle must agree with every value already recorded in the partial table. The compiled
trace is then given exactly by filtering the original trace in first-occurrence order,
contains no repetitions, and makes no query at a key initially known. Different paths
may still query the same key; the guarantee is within a single execution.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §3.5, oracle-machine semantics and Definition 3.6, p. 70,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text defines unit-cost oracle
queries. The normal form and ordered trace equality are additional results for this finite
tree model. -/
theorem normal {K V : Type*} [DecidableEq K] (O : K → Bool) (t : Tree K V) (h : K → Option Bool)
    (ag : ∀ k b, h k = some b → O k = b) :
    let a := run O t; let b := run O (specialize t h)
    b.1=fresh (fun k => (h k).isSome) a.1 ∧ b.2=a.2 ∧ b.1.Nodup ∧ ∀ k ∈ b.1, h k=none := by
  have aux (s : List K) (seen : K → Bool) :
      (fresh seen s).Nodup ∧ ∀ k ∈ fresh seen s, seen k=false := by
    induction s generalizing seen with
    | nil => simp [fresh]
    | cons k s ih => cases e : seen k with
      | true => simpa [fresh,e] using ih seen
      | false => have ⟨nd,mem⟩ := ih (Function.update seen k true)
                 simp [fresh,e,nd,List.nodup_cons]; grind [Function.update_apply]
  have sim (s : Tree K V) (c : K → Option Bool) (hc : ∀ k b, c k=some b → O k=b) :
      run O (specialize s c)=(fresh (fun k => (c k).isSome) (run O s).1,(run O s).2) := by
    induction s generalizing c with
    | done v => rfl
    | ask k n y hn hy =>
      have agree' (j b) (hj : Function.update c k (some (O k)) j=some b) : O j=b := by
        by_cases eq : j=k
        · subst j; simpa using hj
        · exact hc j b (by simpa [Function.update_of_ne eq] using hj)
      have dom : (fun j => (Function.update c k (some (O k)) j).isSome)=
          Function.update (fun j => (c j).isSome) k true := by
        funext j; by_cases hj : j=k <;> simp [hj]
      cases ck : c k with
      | some b => have e := hc _ _ ck; cases b <;> simp [specialize,ck,e,run,fresh,hn c hc,hy c hc]
      | none => have n' := hn _ agree'; have y' := hy _ agree'
                cases e : O k <;> simp_all [specialize,run,fresh]
  dsimp only; rw [sim t h ag]; simp only [true_and]
  have p := aux (run O t).1 (fun k => (h k).isSome)
  exact ⟨p.1,by simpa using p.2⟩

end OracleCache
