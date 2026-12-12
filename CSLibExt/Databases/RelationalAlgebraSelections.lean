/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.RelationalAlgebra

/-!
# Eliminating compound selection conditions

This file extends `CSLibExt.Databases.RelationalAlgebra` without changing it. A selection
condition is *atomic* when it is an equality `a = c` of an attribute with a constant or an
equality `a = b` of two attributes. Every relational algebra query can be rewritten into one whose
selections are all atomic: the always-true selection is dropped, a negated selection becomes a
difference, and a conjunctive selection becomes two successive selections.

* `Cond.IsAtom`, `Expr.AtomicSel`: atomic conditions, and queries all of whose selections are
  atomic.
* `Expr.selElim`, `Expr.elimSel`: the rewriting of one selection and of a whole query.
* `Expr.eval_elimSel`, `Expr.schema_elimSel`, `Expr.atomicSel_elimSel`, `Expr.equiv_elimSel`:
  the rewritten query has the same value on every database and the same schema, its selections
  are atomic, and it is equivalent to the original query.

## References

* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  Exercise 5.4(c) and (e).
-/

@[expose] public section

namespace Cslib.Databases

variable {N A D : Type*}

/-- **Atomic selection conditions.** A selection condition is atomic when it is an equality
$a = c$ of an attribute $a$ with a constant $c$ or an equality $a = b$ of two attributes. -/
def Cond.IsAtom : Cond A D → Prop
  | .eqConst _ _ => True
  | .eqAttr _ _ => True
  | _ => False

namespace Expr

/-- **Queries with atomic selections.** A relational algebra query has atomic selections when
the condition of each of its selections is atomic. -/
def AtomicSel : Expr N A D → Prop
  | .rel _ => True
  | .select c e => c.IsAtom ∧ e.AtomicSel
  | .project _ e => e.AtomicSel
  | .join e e' => e.AtomicSel ∧ e'.AtomicSel
  | .union e e' => e.AtomicSel ∧ e'.AtomicSel
  | .diff e e' => e.AtomicSel ∧ e'.AtomicSel
  | .rename _ e => e.AtomicSel

/-- **Rewriting one selection.** The selection $\sigma_c(e)$ of a query $e$, with $c$ decomposed
into atomic selections: $\sigma_{\mathrm{true}}(e)$ becomes $e$, an atomic selection is kept,
$\sigma_{\neg c}(e)$ becomes the difference $e - \sigma_c(e)$, and $\sigma_{c \land c'}(e)$
becomes $\sigma_c(\sigma_{c'}(e))$, with the inner selections rewritten in turn. The query $e$
itself is not rewritten. -/
def selElim : Cond A D → Expr N A D → Expr N A D
  | .tt, e => e
  | .eqConst a d, e => .select (.eqConst a d) e
  | .eqAttr a b, e => .select (.eqAttr a b) e
  | .not c, e => .diff e (selElim c e)
  | .and c c', e => selElim c (selElim c' e)

/-- **Rewriting a query.** Every selection of a relational algebra query is rewritten with
`selElim`, from the inside out; the other operators are kept. -/
def elimSel : Expr N A D → Expr N A D
  | .rel n => .rel n
  | .select c e => selElim c e.elimSel
  | .project T e => .project T e.elimSel
  | .join e e' => .join e.elimSel e'.elimSel
  | .union e e' => .union e.elimSel e'.elimSel
  | .diff e e' => .diff e.elimSel e'.elimSel
  | .rename f e => .rename f e.elimSel

/-- The rewriting of a selection of a query with atomic selections has atomic selections. -/
theorem atomicSel_selElim :
    ∀ (c : Cond A D) (e : Expr N A D), e.AtomicSel → (selElim c e).AtomicSel
  | .tt, _, h => h
  | .eqConst _ _, _, h => ⟨trivial, h⟩
  | .eqAttr _ _, _, h => ⟨trivial, h⟩
  | .not c, _, h => ⟨h, atomicSel_selElim c _ h⟩
  | .and c c', _, h => atomicSel_selElim c _ (atomicSel_selElim c' _ h)

/-- **The rewritten query has atomic selections.** -/
theorem atomicSel_elimSel : ∀ e : Expr N A D, e.elimSel.AtomicSel
  | .rel _ => trivial
  | .select c e => atomicSel_selElim c _ (atomicSel_elimSel e)
  | .project _ e => atomicSel_elimSel e
  | .join e e' => ⟨atomicSel_elimSel e, atomicSel_elimSel e'⟩
  | .union e e' => ⟨atomicSel_elimSel e, atomicSel_elimSel e'⟩
  | .diff e e' => ⟨atomicSel_elimSel e, atomicSel_elimSel e'⟩
  | .rename _ e => atomicSel_elimSel e

/-- **A rewritten selection has the value of the selection.** For every selection condition
$c$, query $e$ and database $\mathrm{db}$, the rewriting of $\sigma_c(e)$ evaluates on
$\mathrm{db}$ to the selection by $c$ of the value of $e$. -/
theorem eval_selElim [DecidableEq D] [Fintype A] [DecidableEq A] (db : N → Finset (Tuple A D)) :
    ∀ (c : Cond A D) (e : Expr N A D), (selElim c e).eval db = Databases.select c (e.eval db)
  | .tt, e => by
    ext t
    simp [selElim, Databases.select, Cond.eval]
  | .eqConst _ _, _ => rfl
  | .eqAttr _ _, _ => rfl
  | .not c, e => by
    ext t
    simp only [selElim, eval, eval_selElim db c e, Databases.select, Finset.mem_sdiff,
      Finset.mem_filter, Cond.eval]
    cases h : c.eval t
    · simp [h]
    · simp [h]
  | .and c c', e => by
    ext t
    simp only [selElim, eval_selElim db c, eval_selElim db c', Databases.select,
      Finset.mem_filter, Cond.eval, Bool.and_eq_true]
    tauto

/-- **The rewritten query has the value of the query** on every database. -/
theorem eval_elimSel [DecidableEq D] [Fintype A] [DecidableEq A] (db : N → Finset (Tuple A D)) :
    ∀ e : Expr N A D, e.elimSel.eval db = e.eval db
  | .rel _ => rfl
  | .select c e => by simp only [elimSel, eval, eval_selElim, eval_elimSel db e]
  | .project T e => by simp only [elimSel, eval, eval_elimSel db e]
  | .join e e' => by simp only [elimSel, eval, eval_elimSel db e, eval_elimSel db e']
  | .union e e' => by simp only [elimSel, eval, eval_elimSel db e, eval_elimSel db e']
  | .diff e e' => by simp only [elimSel, eval, eval_elimSel db e, eval_elimSel db e']
  | .rename f e => by simp only [elimSel, eval, eval_elimSel db e]

/-- **A rewritten selection has the schema of the selection.** For a database schema
$\mathrm{sch}$, the rewriting of $\sigma_c(e)$ is well-formed with schema $S$ exactly when $e$
has schema $S$ and every attribute of $c$ lies in $S$. -/
theorem schema_selElim [DecidableEq A] (sch : N → Finset A) :
    ∀ (c : Cond A D) (e : Expr N A D), (selElim c e).schema sch =
      (e.schema sch).bind fun S => if c.attrs ⊆ S then some S else none
  | .tt, e => by
    rw [selElim]
    cases e.schema sch with
    | none => rfl
    | some S => simp [Cond.attrs]
  | .eqConst _ _, _ => rfl
  | .eqAttr _ _, _ => rfl
  | .not c, e => by
    simp only [selElim, schema, schema_selElim sch c e]
    cases e.schema sch with
    | none => rfl
    | some S => by_cases hc : c.attrs ⊆ S <;> simp [hc, Cond.attrs]
  | .and c c', e => by
    simp only [selElim, schema_selElim sch c, schema_selElim sch c' e]
    cases e.schema sch with
    | none => rfl
    | some S =>
      by_cases hc' : c'.attrs ⊆ S
      · by_cases hc : c.attrs ⊆ S
        · simp [hc, hc', Cond.attrs, Finset.union_subset_iff]
        · simp [hc, hc', Cond.attrs, Finset.union_subset_iff]
      · simp [hc', Cond.attrs, Finset.union_subset_iff]

/-- **The rewritten query has the schema of the query.** -/
theorem schema_elimSel [DecidableEq A] (sch : N → Finset A) :
    ∀ e : Expr N A D, e.elimSel.schema sch = e.schema sch
  | .rel _ => rfl
  | .select c e => by simp only [elimSel, schema_selElim, schema_elimSel sch e, schema]
  | .project T e => by simp only [elimSel, schema, schema_elimSel sch e]
  | .join e e' => by simp only [elimSel, schema, schema_elimSel sch e, schema_elimSel sch e']
  | .union e e' => by simp only [elimSel, schema, schema_elimSel sch e, schema_elimSel sch e']
  | .diff e e' => by simp only [elimSel, schema, schema_elimSel sch e, schema_elimSel sch e']
  | .rename f e => by simp only [elimSel, schema, schema_elimSel sch e]

/-- **Compound selections reduce to atomic selections and difference.** Let $\mathrm{sch}$ be a
database schema and $e$ a well-formed relational algebra query with schema $S$. Then the query
obtained by rewriting every selection of $e$ is equivalent to $e$: it has schema $S$ and the same
value on every database conforming to $\mathrm{sch}$. Selection conditions are built from the
always-true condition, atomic equalities, $\neg$ and $\land$. Compare Abiteboul, Hull and Vianu,
*Foundations of Databases*, Exercise 5.4(c) and (e), p. 98; the reduction for conditions without
disjunction, using selection and difference only, is derived here. -/
theorem equiv_elimSel [DecidableEq D] [Fintype A] [DecidableEq A] {sch : N → Finset A}
    {e : Expr N A D} {S : Finset A} (he : e.schema sch = some S) : Expr.Equiv sch e e.elimSel :=
  ⟨S, he, (schema_elimSel sch e).trans he, fun db _ => (eval_elimSel db e).symm⟩

end Expr

end Cslib.Databases
