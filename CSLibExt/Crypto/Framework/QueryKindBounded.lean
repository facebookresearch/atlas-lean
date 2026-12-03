/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Monadic

/-!
# Per-kind oracle query budgets

A classification of the oracle interface assigns each query a kind. A cap for one kind counts
only queries of that kind, not other queries or private draws. The computation rules let clients
reason about budgets using the public program constructors, independently of how `WithSample`
encodes its operations. This is the query-count form of the separate resource budgets in
Bellare, Desai, Jokipii, and Rogaway, *A Concrete Security Treatment of Symmetric Encryption:
Analysis of the DES Modes of Operation*, FOCS 1997, Section 2, Definition 1.
-/

@[expose] public section

namespace Cslib.Crypto.Framework

universe u

variable {K X : Type*} {P : PFunctor.{u, u}} {Smp : SampleFam.{u}} [DecidableEq K]

local notation "cost(" kind ", " k ")" => Sum.elim (fun _ => false) (fun a => decide (kind a = k))

/-- **Query budget for one oracle kind.** In the program `c`, at most `q` queries of kind `k`
can occur along any path. The total classification `kind` labels oracle queries; private draws
and queries of any other kind do not consume this budget. -/
def QueryKindBounded (kind : P.A → K) (k : K) (q : ℕ) (c : (WithSample Smp P).FreeM X) : Prop :=
  FreeM.CostBoundedWith (cost(kind, k)) (fun _ _ => True) q c

/-- **Returning uses no queries.** A return fits every budget for every kind. -/
@[simp] theorem queryKindBounded_pure (kind : P.A → K) (k : K) (q : ℕ) (x : X) :
    QueryKindBounded (Smp := Smp) kind k q (pure x) :=
  (FreeM.costBoundedWith_pure q x).2 trivial

/-- **Private draws do not consume a query budget.** A sampling node meets the cap exactly when
all of its continuations meet that same cap. -/
@[simp] theorem queryKindBounded_sampleThen (kind : P.A → K) (k : K) (q : ℕ)
    (i : Smp.ι) (cont : Smp.B i → (WithSample Smp P).FreeM X) :
    QueryKindBounded kind k q (sampleThen i cont) ↔ ∀ b, QueryKindBounded kind k q (cont b) :=
  FreeM.costBoundedWith_liftBind_of_free rfl q

/-- **A query consumes one unit only in its own kind.** In the counted kind, the budget must be
positive and every continuation must fit the budget reduced by one. In any other kind every
continuation must fit the unchanged budget, including when it is zero. -/
theorem queryKindBounded_queryThen (kind : P.A → K) (k : K) (q : ℕ)
    (a : P.A) (cont : P.B a → (WithSample Smp P).FreeM X) :
    QueryKindBounded kind k q (queryThen a cont) ↔
      if kind a = k then 0 < q ∧ ∀ b, QueryKindBounded kind k (q - 1) (cont b)
      else ∀ b, QueryKindBounded kind k q (cont b) := by
  by_cases h : kind a = k
  · have hc : (cost(kind, k)) (Sum.inr (α := Smp.ι) a) = true := by simpa
    cases q with
    | zero =>
      simp only [ite_eq_left h, Nat.lt_irrefl, false_and, iff_false]
      exact FreeM.not_costBoundedWith_zero_of_costly hc
    | succ q =>
      simp only [ite_eq_left h, Nat.zero_lt_succ, true_and, Nat.succ_sub_one]
      exact FreeM.costBoundedWith_liftBind_of_costly hc q
  · have hc : (cost(kind, k)) (Sum.inr (α := Smp.ι) a) = false := by simpa
    rw [ite_eq_right h]
    exact FreeM.costBoundedWith_liftBind_of_free hc q

end Cslib.Crypto.Framework
