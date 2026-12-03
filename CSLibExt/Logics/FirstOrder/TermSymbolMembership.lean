/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.Symbols

/-!
# Membership in the vocabulary of a first-order term

These lemmas characterize occurrence in a variable and in an application, including nullary
applications, without requiring clients to unfold `termSymbols`.
-/

public section

namespace Cslib.Logic.FOL

open FirstOrder FirstOrder.Language

variable {L : Language} {α : Type*} {n k : ℕ} {s : L.Symbols}

/-- **Variables have no language symbols.** No function or relation symbol occurs in a variable,
whether free or bound. -/
@[simp] theorem notMem_termSymbols_var (x : α ⊕ Fin n) :
    s ∉ termSymbols (Term.var x) := by
  simp [termSymbols]

/-- **Symbols in an application.** A language symbol occurs in $f(t_1,\dots,t_k)$ if and
only if it is the outer function symbol $f$ at arity $k$ or occurs in an argument. -/
@[simp] theorem mem_termSymbols_func_iff {f : L.Functions k} {ts : Fin k → L.Term (α ⊕ Fin n)} :
    s ∈ termSymbols (Term.func f ts) ↔ s = Sum.inl ⟨k, f⟩ ∨ ∃ i, s ∈ termSymbols (ts i) := by
  simp [termSymbols]

end Cslib.Logic.FOL
