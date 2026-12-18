/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.RelationalAlgebraOperators

/-!
# Tests for the non-redundancy of the named relational algebra operators

Statement pins. The operator sets are computed on small queries, and the witness queries of the
four theorems are well-formed: their schemas are defined.
-/

@[expose] public section

namespace Cslib.Databases.RelationalAlgebraOperatorsTests

open Cslib.Databases Cslib.Databases.Expr

/-- Pin: join is not redundant. -/
example : ∀ e : Expr (Fin 2) (Fin 2) Bool,
    e.operators ⊆ {Operator.select, Operator.project, Operator.union, Operator.rename} →
    ¬ Expr.Equiv (fun n : Fin 2 => ({n} : Finset (Fin 2))) (.join (.rel 0) (.rel 1)) e :=
  join_not_redundant

/-- Pin: union is not redundant. -/
example : ∀ e : Expr (Fin 2) (Fin 1) Bool,
    e.operators ⊆ {Operator.select, Operator.project, Operator.join, Operator.rename} →
    ¬ Expr.Equiv (fun _ : Fin 2 => (Finset.univ : Finset (Fin 1))) (.union (.rel 0) (.rel 1)) e :=
  union_not_redundant

/-- The operators of a query are those it uses. -/
example : (Expr.project {0} (.join (.rel 0) (.rel 1)) : Expr (Fin 2) (Fin 2) Bool).operators =
    {Operator.project, Operator.join} := by
  decide

/-- The witness of `join_not_redundant` is well-formed, with schema `{0, 1}`. -/
example : (Expr.join (.rel 0) (.rel 1) : Expr (Fin 2) (Fin 2) Bool).schema
    (fun n : Fin 2 => ({n} : Finset (Fin 2))) = some {0, 1} := by
  decide

/-- The witness of `rename_not_redundant` is well-formed, with schema `{1}`. -/
example : (Expr.rename (_root_.Equiv.swap 0 1) (.rel 0) : Expr (Fin 1) (Fin 2) Bool).schema
    (fun _ : Fin 1 => ({0} : Finset (Fin 2))) = some {1} := by
  decide

/-- A projection onto all attributes keeps the base schema: `π_{0,1}` of the base relation over
`{0, 1}` has schema `{0, 1}`. -/
example : (Expr.project {0, 1} (.rel 0) : Expr (Fin 1) (Fin 2) Bool).schema
    (fun _ : Fin 1 => ({0, 1} : Finset (Fin 2))) = some {0, 1} := by
  decide

end Cslib.Databases.RelationalAlgebraOperatorsTests
