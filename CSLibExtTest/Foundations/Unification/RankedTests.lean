/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Foundations.Unification.Ranked
meta import CSLibExt.Foundations.Unification.Ranked
meta import Mathlib.Init

/-!
# Regression tests for ranked-term unification
-/

set_option autoImplicit false

namespace Cslib.Unification

private inductive Symbol where
  | atom
  | unary
  | binary
  deriving DecidableEq

private def arity : Symbol → ℕ
  | .atom => 0
  | .unary => 1
  | .binary => 2

private abbrev T := RankedTerm arity 0

private def atom : T := RankedTerm.symbol (arity := arity) Symbol.atom

private def call (t : T) : T :=
  .app (RankedTerm.symbol (arity := arity) Symbol.unary) t

private def pair (s t : T) : T :=
  (RankedTerm.symbol (arity := arity) Symbol.binary).applyArgs fun i ↦ if i.val = 0 then s else t

private def firstArg (t : T) : RankedTerm arity 1 :=
  .app (RankedTerm.symbol (arity := arity) Symbol.binary) t

/-- The binary head is curried on the left; each nested argument stays full. -/
example : (pair (call (.var 2)) atom).encode =
    .node (.node (.const .binary) (.node (.const .unary) (.var 2))) (.const .atom) := rfl

/-- An arbitrary binary substitution need not preserve the encoded image. -/
example : RankedTerm.remainingArity arity
    ((call (.var 0)).encode.subst fun _ ↦ .node (.var 1) (.var 2)) = none := rfl

/-- Substitution preserves the index even at a partial application spine. -/
example (s : RankedTerm.Substitution arity) :
    RankedTerm.remainingArity arity
      ((firstArg (.var 0)).encode.subst (RankedTerm.encodeSubst s)) = some 1 :=
  RankedTerm.remainingArity_subst (fun x ↦ RankedTerm.remainingArity_encode (s x))
    (RankedTerm.remainingArity_encode (firstArg (.var 0)))

/-- Decode a raw partial spine and substitute into the resulting ranked syntax. -/
example :
    (RankedTerm.decode arity (n := 1) (.node (.const .binary) (.var 0)) (by rfl)).subst
      (fun x ↦ if x = 0 then atom else .var x) = firstArg atom := by
  rfl

/-- Different equations may have different ranks, as long as each pair agrees. -/
example : RankedTerm.ArityCompatible arity
    [(atom.encode, atom.encode), ((firstArg atom).encode, (firstArg atom).encode)] := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨0, rfl, rfl⟩
  · exact ⟨1, rfl, rfl⟩

/-- Within a single equation, a full term and a partial spine do not agree in rank. -/
example : ¬ RankedTerm.ArityCompatible arity [(atom.encode, (firstArg atom).encode)] := by
  intro h
  obtain ⟨n, hl, hr⟩ := h _ (List.mem_singleton_self _)
  have h₀ : 0 = n := Option.some.inj hl
  have h₁ : 1 = n := Option.some.inj hr
  exact Nat.zero_ne_one (h₀.trans h₁.symm)

private def decomposed : RankedTerm.System arity :=
  [(pair (.var 0) (call (.var 1)), pair atom (call (.var 0)))]

-- Decomposition and elimination compose; both bindings become the nullary term.
#guard (unify (RankedTerm.encodeSystem decomposed)).map (fun s ↦ (s 0, s 1, s 9)) ==
  some (Term.const Symbol.atom, Term.const Symbol.atom, Term.var 9)

/-- The same successful computation admits a ranked MGU, not just a raw unifier. -/
example (s : Subst Symbol) (hs : unify (RankedTerm.encodeSystem decomposed) = some s) :
    ∃ τ : RankedTerm.Substitution arity,
      RankedTerm.encodeSubst τ = s ∧ RankedTerm.Solves τ decomposed ∧
        ∀ u : RankedTerm.Substitution arity, RankedTerm.Solves u decomposed →
          ∀ x, u x = (τ x).subst u :=
  RankedTerm.exists_solved_of_unify_encodeSystem hs

private def cyclic : RankedTerm.System arity := [(.var 0, call (.var 0))]

-- The occurs check rejects a cyclic equation between full terms.
#guard (unify (RankedTerm.encodeSystem cyclic)).isNone

example : unify (RankedTerm.encodeSystem cyclic) = none := by
  refine (RankedTerm.unify_encodeSystem_eq_none_iff cyclic).mpr ?_
  intro s hs
  let t : Term Symbol := .node (.const Symbol.unary) (.var 0)
  have h := (RankedTerm.solves_iff_unifies s cyclic).mp hs
  have he : (Term.var 0).subst (RankedTerm.encodeSubst s) =
      t.subst (RankedTerm.encodeSubst s) :=
    h (.var 0, t) (by simp [cyclic, RankedTerm.encodeSystem, call, RankedTerm.encode, t])
  exact Term.subst_ne_of_mem (t := t) (x := 0) (by simp [t, Term.vars]) (by simp [t]) _ he

-- An applied unary symbol and a nullary symbol do not unify.
#guard (unify (RankedTerm.encodeSystem ([(call (.var 0), atom)] : RankedTerm.System arity))).isNone

end Cslib.Unification
