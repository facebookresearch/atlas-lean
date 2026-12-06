/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.PiCalculus.Basic

/-!
# Harmony between reduction and late labelled transitions

The labelled rules use the existing de Bruijn syntax and capture-avoiding substitution.
-/

public section

namespace Cslib.PiCalculus

/-- The fragment with zero, prefixes, parallel composition and restriction. -/
def Proc.InHarmonyFragment : Proc → Prop
  | .nil => True
  | .out _ _ p | .inp _ p | .nu p => p.InHarmonyFragment
  | .par p q => p.InHarmonyFragment ∧ q.InHarmonyFragment
  | .sum _ _ | .repl _ => False

/-- Late actions. Input and bound output bind variable zero in their derivative. -/
inductive LateAction where
  | input (a : Name)
  | output (a b : Name)
  | boundOutput (a : Name)
  | tau
  deriving DecidableEq, Repr

/-- Move an action's free names beneath a restriction. -/
def LateAction.lift : LateAction → LateAction
  | .input a => .input (liftName 0 a)
  | .output a b => .output (liftName 0 a) (liftName 0 b)
  | .boundOutput a => .boundOutput (liftName 0 a)
  | .tau => .tau

/-- Move a parallel partner beneath the fresh binder of a bound action. -/
def LateAction.parallelPartner : LateAction → Proc → Proc
  | .input _, q | .boundOutput _, q => liftProc 0 q
  | .output _ _, q | .tau, q => q

/-- Exchange the action binder and restriction binder when both are present. -/
def LateAction.restrictDerivative : LateAction → Proc → Proc
  | .input _, q | .boundOutput _, q => .nu (swapProc 0 q)
  | .output _ _, q | .tau, q => .nu q

/-- The late labelled rules, including open and close, independently of reduction.
Lifting in `parL`, `parR`, `res` and `open` encodes the freshness side conditions. -/
inductive LateTransition : Proc → LateAction → Proc → Prop
  | input (a : Name) (p : Proc) :
      LateTransition (.inp a p) (.input a) p
  | output (a b : Name) (p : Proc) :
      LateTransition (.out a b p) (.output a b) p
  | parL {p p' q : Proc} {α : LateAction} :
      LateTransition p α p' →
      LateTransition (.par p q) α (.par p' (α.parallelPartner q))
  | parR {p p' q : Proc} {α : LateAction} :
      LateTransition p α p' →
      LateTransition (.par q p) α (.par (α.parallelPartner q) p')
  | res {p p' : Proc} {α : LateAction} :
      LateTransition p α.lift p' →
      LateTransition (.nu p) α (α.restrictDerivative p')
  | open {p p' : Proc} {a : Name} :
      LateTransition p (.output (liftName 0 a) (.var 0)) p' →
      LateTransition (.nu p) (.boundOutput a) p'
  | commL {p p' q q' : Proc} {a b : Name} :
      LateTransition p (.output a b) p' → LateTransition q (.input a) q' →
      LateTransition (.par p q) .tau (.par p' (subst q' b))
  | commR {p p' q q' : Proc} {a b : Name} :
      LateTransition p (.input a) p' → LateTransition q (.output a b) q' →
      LateTransition (.par p q) .tau (.par (subst p' b) q')
  | closeL {p p' q q' : Proc} {a : Name} :
      LateTransition p (.boundOutput a) p' → LateTransition q (.input a) q' →
      LateTransition (.par p q) .tau (.nu (.par p' q'))
  | closeR {p p' q q' : Proc} {a : Name} :
      LateTransition p (.input a) p' → LateTransition q (.boundOutput a) q' →
      LateTransition (.par p q) .tau (.nu (.par p' q'))

/-- **Harmony for the π-calculus.** On the fragment without sums or replication,
structural congruence transports every late labelled transition to a congruent derivative,
and reduction is equivalent to a `τ` transition followed by structural congruence.
The fragment hypothesis selects precisely zero, input/output prefixes, parallel composition
and restriction from `Proc`. Bound-action derivatives have one additional de Bruijn binder;
free channel constants are unrestricted.

G. Cecilia and A. Momigliano, *A Beluga formalization of the harmony lemma in the π-calculus*,
LFMTP 2024, EPTCS 404, pp. 1–17, Sections 2 and 2.4:
https://gabrielececilia.github.io/papers/lfmpt24-paper.pdf. -/
theorem_wanted harmony {p : Proc} (hfragment : p.InHarmonyFragment) :
    (∀ (p' : Proc) (α : LateAction) (q : Proc),
      Cong p p' → LateTransition p' α q →
      ∃ q', LateTransition p α q' ∧ Cong q' q) ∧
    (∀ q : Proc, Step p q ↔ ∃ q', LateTransition p .tau q' ∧ Cong q' q)

end Cslib.PiCalculus
