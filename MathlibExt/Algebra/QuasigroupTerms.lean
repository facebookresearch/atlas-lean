/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Notation

/-!
# Terms in the quasigroup signature

Terms over the variables `x₀, x₁, …` in the quasigroup signature (multiplication, left and
right division), algebras of that signature, and the value of a term under an assignment.

## References

* E. I. Khukhro and V. D. Mazurov (eds.), *Unsolved Problems in Group Theory: The Kourovka
  Notebook*, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.41.
-/

@[expose] public section

namespace MathlibExt.Algebra.FiniteAlgebraFiniteBasisKourovka2Problem41Wanted

/-- Terms in the quasigroup signature (multiplication `·`, left division `\`, right division `/`)
over the variables `x₀, x₁, …`. -/
inductive QTerm
  | var : ℕ → QTerm
  | mul : QTerm → QTerm → QTerm
  | ldiv : QTerm → QTerm → QTerm
  | rdiv : QTerm → QTerm → QTerm

/-- An algebra of the quasigroup signature on `Q`: multiplication, left and right division. -/
abbrev QOps (Q : Type) := (Q → Q → Q) × (Q → Q → Q) × (Q → Q → Q)

/-- The value of a term under the assignment `x : ℕ → Q`. -/
def QTerm.eval {Q : Type} (o : QOps Q) (x : ℕ → Q) : QTerm → Q
  | .var i => x i
  | .mul s t => o.1 (s.eval o x) (t.eval o x)
  | .ldiv s t => o.2.1 (s.eval o x) (t.eval o x)
  | .rdiv s t => o.2.2 (s.eval o x) (t.eval o x)

end MathlibExt.Algebra.FiniteAlgebraFiniteBasisKourovka2Problem41Wanted
