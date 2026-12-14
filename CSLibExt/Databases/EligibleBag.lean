/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.KRelation
public import Mathlib.Data.Finsupp.Basic

/-!
# The eligible bag of observations

An observation survives when at least one grant matches it. How many grants witness the match does
not change how many copies of the observation survive.

Let `M` be a finite bag of observations with multiplicities `M o` and a total unit key `key o`. Let
`G` be a finite bag of grants `(a, q, b, e)`: unit, purpose, start and end. Keys and purposes have
ordinary equality; times belong to one linear order, of which only the preorder is used. Fix a time
`t` and a purpose `p`. A unit `a` is authorized (`Authorized`) when some grant `(a', q, b, e)` in
`G` (a grant belongs to the bag when its multiplicity is positive) has `a' = a`, `q = p` and
`b ≤ t < e`. The **eligible bag** (`eligibleBag`) has multiplicity `M o` at an observation `o`
whose key is authorized and `0` at every other observation; its support is contained in that of
`M`.

This is a correlated existence test, not a join followed by `DISTINCT`: two genuine input
occurrences may be equal after projection and both contribute. The interval is half open, so an
empty interval never matches. Time is the time of the query, not the acquisition time of the
observation. Keys, intervals and purposes are stipulated inputs of this mathematical model.

## Main definitions

* `Cslib.Databases.Grant`: a grant `(unit, purpose, start, end)`.
* `Cslib.Databases.Authorized`: some grant of the bag covers the unit, the time and the purpose.
* `Cslib.Databases.eligibleBag`: the observations whose unit is authorized.

## References

* [PostgreSQL 16, §9.23.1, `EXISTS`](https://www.postgresql.org/docs/16/functions-subquery.html) and
  [§8.17.3, inclusive and exclusive bounds](https://www.postgresql.org/docs/16/rangetypes.html).
* [T. J. Green, G. Karvounarakis and V. Tannen, *Provenance Semirings* (§3, Definitions
  3.1–3.2)][green2007provenance].
-/

@[expose] public section

namespace Cslib.Databases

variable {Obs K P T : Type*}

/-- A grant `(a, q, b, e)`: the unit `a`, the purpose `q`, and the start `b` and end `e` of the
interval of times that the grant covers.

Source: [PostgreSQL 16, §8.17.3, inclusive and exclusive
bounds](https://www.postgresql.org/docs/16/rangetypes.html): an inclusive bound `[` includes its
boundary point and an exclusive bound `)` does not, so `[b, e)` contains `t` exactly when
`b ≤ t < e`. The page's standing assumption `b ≤ e` is not made here: a grant with `¬ b < e` covers
no time. The columns here are an example, not a policy prescribed by SQL. -/
abbrev Grant (K P T : Type*) : Type _ := K × P × T × T

/-- A unit `a` is authorized at time `t` for purpose `p` by the bag `G` of grants when some grant
of `G` (one with positive multiplicity) has unit `a`, purpose `p` and an interval `b ≤ t < e` that
contains `t`; how many grants do, and how many copies of each, makes no difference.

Source: [PostgreSQL 16, §9.23.1,
`EXISTS`](https://www.postgresql.org/docs/16/functions-subquery.html): the correlated example
gives at most one output per outer row even with several matches. -/
def Authorized [Preorder T] (G : Grant K P T →₀ ℕ) (a : K) (t : T) (p : P) : Prop :=
  ∃ g ∈ G.support, g.1 = a ∧ g.2.1 = p ∧ g.2.2.1 ≤ t ∧ t < g.2.2.2

open Classical in
/-- The **eligible bag** `E(M, G, t, p)` of the bag `M` of observations, with unit key `key`, for
the grant bag `G`, time `t` and purpose `p`: the multiplicity at `o` is `M o` if the unit `key o` is
authorized (`Authorized G (key o) t p`) and `0` otherwise. It is finitely supported, and its support
is contained in that of `M` (`support_eligibleBag_subset`).

Source: [T. J. Green, G. Karvounarakis and V. Tannen, *Provenance Semirings* (§3,
Definitions 3.1–3.2)][green2007provenance]: finite support (Definition 3.1) and selection, which
multiplies an annotation by a `{0, 1}`-valued predicate (Definition 3.2); over `(ℕ, +, ·, 0, 1)`
this is bag semantics (§3, after Proposition 3.3). -/
noncomputable def eligibleBag [Preorder T] (M : Obs →₀ ℕ) (key : Obs → K)
    (G : Grant K P T →₀ ℕ) (t : T) (p : P) : Obs →₀ ℕ :=
  M.filter fun o => Authorized G (key o) t p

open Classical in
/-- The multiplicity of an observation in the eligible bag is its multiplicity in `M` when its unit
is authorized, and `0` otherwise. -/
theorem eligibleBag_apply [Preorder T] (M : Obs →₀ ℕ) (key : Obs → K) (G : Grant K P T →₀ ℕ)
    (t : T) (p : P) (o : Obs) :
    eligibleBag M key G t p o = if Authorized G (key o) t p then M o else 0 :=
  Finsupp.filter_apply _ _ _

/-- The support of the eligible bag is contained in the support of `M`, so the eligible bag is a
finite bag. -/
theorem support_eligibleBag_subset [Preorder T] (M : Obs →₀ ℕ) (key : Obs → K)
    (G : Grant K P T →₀ ℕ) (t : T) (p : P) :
    (eligibleBag M key G t p).support ⊆ M.support := by
  intro o ho
  rw [Finsupp.mem_support_iff] at ho ⊢
  rw [eligibleBag_apply] at ho
  by_cases h : Authorized G (key o) t p <;> simp_all

open Classical in
/-- The eligible bag of a bag of rows is the selection, in the positive algebra on `ℕ`-relations,
of the rows whose unit key is authorized.

Source: [T. J. Green, G. Karvounarakis and V. Tannen, *Provenance Semirings* (§3,
Definition 3.2, selection)][green2007provenance]. -/
theorem eligibleBag_eq_select {A D : Type*} [DecidableEq A] {S : Finset A} [Preorder T]
    (M : KRelation D ℕ S) (key : Subtype (Tuple.IsOver (D := D) S) → K)
    (G : Grant K P T →₀ ℕ) (t : T) (p : P) :
    eligibleBag M key G t p =
      (KRelation.positiveAlgebra A D ℕ).select (fun o => Authorized G (key o) t p) M := by
  ext o
  rw [eligibleBag_apply, KRelation.select_apply]

end Cslib.Databases
