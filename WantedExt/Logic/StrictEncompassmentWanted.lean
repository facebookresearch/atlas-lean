/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.ModelTheory.Syntax
public import Mathlib.Order.WellFounded

@[expose] public section

namespace MathlibExt.Logic.StrictEncompassmentWanted

/-- `t` occurs as a subterm of `s`, including at the root. -/
def IsSubterm {L : FirstOrder.Language} {α : Type*} (t : L.Term α) : L.Term α → Prop
  | .var x => t = .var x
  | .func f ts => t = .func f ts ∨ ∃ i, IsSubterm t (ts i)

/-- A subterm of `s` is an instance of `t` under simultaneous substitution for variables. -/
def Encompasses {L : FirstOrder.Language} {α : Type*} (s t : L.Term α) : Prop :=
  ∃ σ : α → L.Term α, IsSubterm (t.subst σ) s

/-- `s` encompasses `t`, but `t` does not encompass `s`. -/
def StrictEncompasses {L : FirstOrder.Language} {α : Type*} (s t : L.Term α) : Prop :=
  Encompasses s t ∧ ¬ Encompasses t s

/-- Strict encompassment of finite ranked terms with variables is transitive, irreflexive,
and has no infinite chain `s₀ ▷ s₁ ▷ ⋯`. `FirstOrder.Language.Term` consists of finite trees
whose function symbols have finite arities. The relation is swapped in `WellFounded` because
Lean excludes chains with the later term as the first argument.

Source: U. Waldmann, *Automated Reasoning*, winter semester 2019/20, §4.6, p. 124,
definition and Lemma 4.32; positions and substitutions: §3.1, pp. 47–48.
https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf -/
public theorem_wanted strictEncompasses_transitive_irreflexive_wellFounded
    (L : FirstOrder.Language) (α : Type*) :
    (∀ s t u : L.Term α,
      StrictEncompasses s t → StrictEncompasses t u → StrictEncompasses s u) ∧
      (∀ s : L.Term α, ¬ StrictEncompasses s s) ∧
      WellFounded (Function.swap (@StrictEncompasses L α))

end MathlibExt.Logic.StrictEncompassmentWanted
