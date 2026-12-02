/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Weak monadic second-order logic of `k` successors
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Basic

/-!
# Weak monadic second-order logic of `k` successors

Syntax (`Term`, `Formula`), weak satisfaction (`Formula.Realize`, set quantifiers over
finite sets) and full satisfaction (`Formula.RealizeStrong`, set quantifiers over arbitrary
sets) of WSkS and SkS, with WSkS-definability (`WSkSDefinable`) deferred.
-/

@[expose] public section

namespace Cslib.Logic.WSkSWanted

/-- Words over `{1, …, k}`: nodes of the infinite `k`-ary tree. `[]` is `ε`; appending
`i : Fin k` is successor `i.val + 1`. -/
abbrev Node (k : ℕ) := List (Fin k)

/-- Terms of WSkS: first-order variables, `ε`, and successor applications. -/
inductive Term (k : ℕ) (n : ℕ) where
  /-- First-order variable. -/
  | var : Fin n → Term k n
  /-- The empty word `ε`. -/
  | eps : Term k n
  /-- Successor application. -/
  | succ : Fin k → Term k n → Term k n

/-- Formulas of WSkS with `n` first-order and `m` second-order variables in scope:
equality and prefix-order atoms on terms, membership of a term in a set variable,
Boolean connectives, and quantification over both sorts. -/
inductive Formula (k : ℕ) : ℕ → ℕ → Type where
  /-- `s = t`. -/
  | eq {n m : ℕ} : Term k n → Term k n → Formula k n m
  /-- `s ≤ t` (prefix order). -/
  | le {n m : ℕ} : Term k n → Term k n → Formula k n m
  /-- `t ∈ X`. -/
  | mem {n m : ℕ} : Term k n → Fin m → Formula k n m
  /-- Falsity. -/
  | bot {n m : ℕ} : Formula k n m
  /-- Negation. -/
  | neg {n m : ℕ} : Formula k n m → Formula k n m
  /-- Conjunction. -/
  | conj {n m : ℕ} : Formula k n m → Formula k n m → Formula k n m
  /-- `∀x. φ`, binding slot zero. -/
  | allNode {n m : ℕ} : Formula k (n + 1) m → Formula k n m
  /-- `∃x. φ`, binding slot zero. -/
  | exNode {n m : ℕ} : Formula k (n + 1) m → Formula k n m
  /-- `∀X. φ`, binding slot zero. -/
  | allSet {n m : ℕ} : Formula k n (m + 1) → Formula k n m
  /-- `∃X. φ`, binding slot zero. -/
  | exSet {n m : ℕ} : Formula k n (m + 1) → Formula k n m

/-- Evaluation of a term: `ε` is `[]`, successor `i` appends `i`. -/
def Term.eval {k n : ℕ} : Term k n → (Fin n → Node k) → Node k
  | .var i, x => x i
  | .eps, _ => []
  | .succ b t, x => t.eval x ++ [b]

/-- Satisfaction in WSkS: first-order variables range over words, `≤` is the prefix order,
and set quantifiers range over finite sets of words. A binder extends only its own
assignment, putting the bound value in slot zero. -/
def Formula.Realize {k n m : ℕ} :
    Formula k n m → (Fin n → Node k) → (Fin m → Finset (Node k)) → Prop
  | .eq s t, x, _ => s.eval x = t.eval x
  | .le s t, x, _ => List.IsPrefix (s.eval x) (t.eval x)
  | .mem t j, x, A => t.eval x ∈ A j
  | .bot, _, _ => False
  | .neg φ, x, A => ¬φ.Realize x A
  | .conj φ ψ, x, A => φ.Realize x A ∧ ψ.Realize x A
  | .allNode φ, x, A => ∀ u : Node k, φ.Realize (Fin.cons u x) A
  | .exNode φ, x, A => ∃ u : Node k, φ.Realize (Fin.cons u x) A
  | .allSet φ, x, A => ∀ U : Finset (Node k), φ.Realize x (Fin.cons U A)
  | .exSet φ, x, A => ∃ U : Finset (Node k), φ.Realize x (Fin.cons U A)

/-- Satisfaction in SkS: as in WSkS except set quantifiers range over arbitrary sets
of words. -/
def Formula.RealizeStrong {k n m : ℕ} :
    Formula k n m → (Fin n → Node k) → (Fin m → Set (Node k)) → Prop
  | .eq s t, x, _ => s.eval x = t.eval x
  | .le s t, x, _ => List.IsPrefix (s.eval x) (t.eval x)
  | .mem t j, x, A => t.eval x ∈ A j
  | .bot, _, _ => False
  | .neg φ, x, A => ¬φ.RealizeStrong x A
  | .conj φ ψ, x, A => φ.RealizeStrong x A ∧ ψ.RealizeStrong x A
  | .allNode φ, x, A => ∀ u : Node k, φ.RealizeStrong (Fin.cons u x) A
  | .exNode φ, x, A => ∃ u : Node k, φ.RealizeStrong (Fin.cons u x) A
  | .allSet φ, x, A => ∀ U : Set (Node k), φ.RealizeStrong x (Fin.cons U A)
  | .exSet φ, x, A => ∃ U : Set (Node k), φ.RealizeStrong x (Fin.cons U A)

/-- WSkS-definability: a set `S` of `m`-tuples of finite sets of words over `{1, …, k}`
(with `k ≥ 1`) is definable in WSkS if it is the set of assignments to the free
(second-order) variables of some formula that satisfy it, i.e. there is `φ` with `m`
free set variables and no free first-order variable with
`S = {A | φ.Realize Fin.elim0 A}`.
Source: H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding,
S. Tison and M. Tommasi, _Tree Automata Techniques and Applications_, 2008,
`https://inria.hal.science/hal-03367725`, Sections 3.3.1 (syntax) and 3.3.2 (semantics,
and the remark on SkS), and Definition 3.3.2. -/
public def_wanted WSkSDefinable {k m : ℕ} (hk : 1 ≤ k)
    (S : Set (Fin m → Finset (Node k))) : Prop

end Cslib.Logic.WSkSWanted
