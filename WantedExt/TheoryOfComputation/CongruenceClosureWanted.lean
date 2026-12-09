/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Batteries.Data.UnionFind.Basic
public import CSLibExt.AutomatedReasoning.CongruenceClosure
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

set_option autoImplicit false

namespace Cslib.CongruenceClosureWanted

open MetaMathlibExt

attribute [local instance] Classical.propDecidable

/-- **Subterms of a ground term**: the term itself and, for an application, the subterms
of both of its sides. -/
noncomputable def subterms : GTerm → Finset GTerm
  | .const c => {.const c}
  | .app t s => insert (GTerm.app t s) (subterms t ∪ subterms s)

/-- **Subterms of a set of equations**: the finite set of subterms of the two sides of the
equations in `E`. -/
noncomputable def subtermClosure (E : Finset (GTerm × GTerm)) : Finset GTerm :=
  E.biUnion (fun e => subterms e.1 ∪ subterms e.2)

/-- **Semantic entailment of a ground equation**: `E ⊨ s = t`, that is, every interpretation
of the constants (`f`) and of `app` (`op`) in a type `D` that satisfies every equation of `E`
equates `s` and `t`. -/
noncomputable def entails (E : Finset (GTerm × GTerm)) (s t : GTerm) : Prop :=
  ∀ (D : Type) (f : ℕ → D) (op : D → D → D),
    (∀ e ∈ E, GTerm.eval f op e.1 = GTerm.eval f op e.2) →
    GTerm.eval f op s = GTerm.eval f op t

/-- **Number of union-find nodes**: the cardinality of `subtermClosure E`, the set of
subterms of the equations `E`. -/
noncomputable def ufSize (E : Finset (GTerm × GTerm)) : ℕ :=
  Fintype.card ↥(subtermClosure E)

/-- **Union-find node of a term**: the index of a term of `subtermClosure E`, the set of
subterms of the equations `E`, under a fixed enumeration of that set, and `0` for a term
outside it. -/
noncomputable def termIndex (E : Finset (GTerm × GTerm)) (s : GTerm) : ℕ :=
  if h : s ∈ subtermClosure E then
    (Fintype.equivFin ↥(subtermClosure E) ⟨s, h⟩).val
  else 0

/-- **Initial union-find structure**: `ufSize E` isolated nodes, a singleton class for each
term of `subtermClosure E`, the set of subterms of the equations `E`. -/
noncomputable def initUF (E : Finset (GTerm × GTerm)) : Batteries.UnionFind :=
  (List.range (ufSize E)).foldl (fun uf _ => uf.push) Batteries.UnionFind.empty

/-- **Union of the equations**: starting from `initUF E`, merge the classes of the nodes of
`s` and `t` for each equation `(s, t)` of `E`. -/
noncomputable def unionEquations (E : Finset (GTerm × GTerm)) : Batteries.UnionFind :=
  E.toList.foldl (fun uf e => uf.union! (termIndex E e.1) (termIndex E e.2)) (initUF E)

/-- **Congruence merge of two applications**: for `s = app s₁ s₂` and `t = app t₁ t₂`,
merge the classes of the nodes of `s` and `t` when the nodes of `s₁` and `t₁` and those of
`s₂` and `t₂` are already in the same classes; otherwise no classes are merged. -/
noncomputable def mergeIfCongruent (E : Finset (GTerm × GTerm))
    (uf : Batteries.UnionFind) (s t : GTerm) : Batteries.UnionFind :=
  match s, t with
  | GTerm.app s₁ s₂, GTerm.app t₁ t₂ =>
    let (uf₁, b₁) := uf.checkEquivD (termIndex E s₁) (termIndex E t₁)
    let (uf₂, b₂) := uf₁.checkEquivD (termIndex E s₂) (termIndex E t₂)
    if b₁ && b₂ then uf₂.union! (termIndex E s) (termIndex E t) else uf₂
  | _, _ => uf

/-- **Congruence sweep**: `mergeIfCongruent E` applied to every ordered pair of terms of
`subtermClosure E`, the set of subterms of the equations `E`. -/
noncomputable def congrStep (E : Finset (GTerm × GTerm))
    (uf : Batteries.UnionFind) : Batteries.UnionFind :=
  let S := (subtermClosure E).toList
  S.foldl (fun uf s => S.foldl (fun uf t => mergeIfCongruent E uf s t) uf) uf

/-- **Repeated congruence sweeps**: `congrStep E` applied `fuel` times. -/
noncomputable def congrClosureAux (E : Finset (GTerm × GTerm)) :
    ℕ → Batteries.UnionFind → Batteries.UnionFind
  | 0, uf => uf
  | fuel + 1, uf => congrClosureAux E fuel (congrStep E uf)

/-- **Congruence-closure algorithm by union-find**: start from `unionEquations E`, the
singleton classes on `subtermClosure E` (the set of subterms of the equations `E`) merged
along each equation of `E`, then run `ufSize E * ufSize E + 1` congruence sweeps
(`congrClosureAux`). -/
noncomputable def congruenceClosureUF (E : Finset (GTerm × GTerm)) : Batteries.UnionFind :=
  congrClosureAux E (ufSize E * ufSize E + 1) (unionEquations E)

/-- **Congruence closure by union-find**: the union-find congruence-closure algorithm
terminates and computes the least congruence containing `E` on the subterms of `E`.

Let `E` be a finite set of equations between ground terms (`GTerm`: binary
application `app` with constants as function symbols, the repository's ground-term
model; an `n`-ary application is a curried nest of `app`, as in the Curry
transformation of Nieuwenhuis and Oliveras, Section 3.1.1, whose Proposition 4 shows
that it preserves entailment) and `S` the finite set of their subterms
(`subtermClosure`). The algorithm starts from singleton classes on `S` (`initUF`),
merges the classes of `s` and `t` for each equation (`unionEquations`), and
repeatedly merges `app`-terms with pairwise equivalent arguments (`congrStep`),
for `ufSize E * ufSize E + 1` sweeps. It terminates: the result
`congruenceClosureUF` is a fixpoint of `congrStep`. It computes the least
congruence on `S` containing `E`: for `s, t ∈ S`, ending in the same class is
equivalent to the proved congruence closure `CongClosure` (least by
`congClosure_least`), and hence to semantic entailment `E ⊨ s = t` (`entails`).
Source: G. Nelson and D. C. Oppen, "Fast decision procedures based on congruence
closure", Journal of the ACM 27(2):356–364, 1980; R. Nieuwenhuis and A. Oliveras,
"Fast congruence closure and extensions", Information and Computation
205(4):557–580, 2007, Section 2 and Theorem 9; M. Fredrikson, "Deciding
uninterpreted functions (and arrays)", lecture notes for 15-414, Carnegie Mellon
University, 2023, Section 4.1; D. Kroening and O. Strichman, Decision Procedures:
An Algorithmic Point of View, 2nd ed., Springer, 2016. -/
public theorem_wanted congruenceClosure_unionFind_correct (E : Finset (GTerm × GTerm)) :
    (∀ a b : ℕ,
      Batteries.UnionFind.Equiv (congrStep E (congruenceClosureUF E)) a b ↔
      Batteries.UnionFind.Equiv (congruenceClosureUF E) a b)
    ∧ (∀ s t : GTerm, s ∈ subtermClosure E → t ∈ subtermClosure E →
      (Batteries.UnionFind.Equiv (congruenceClosureUF E)
        (termIndex E s) (termIndex E t) ↔
        CongClosure (fun u v => (u, v) ∈ E) s t))
    ∧ (∀ s t : GTerm, s ∈ subtermClosure E → t ∈ subtermClosure E →
      (Batteries.UnionFind.Equiv (congruenceClosureUF E)
        (termIndex E s) (termIndex E t) ↔
        entails E s t))

end Cslib.CongruenceClosureWanted
