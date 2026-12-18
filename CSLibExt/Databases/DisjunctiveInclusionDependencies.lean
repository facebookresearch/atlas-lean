/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.InclusionDependencies

/-!
# Disjunctive inclusion dependencies

A disjunctive inclusion dependency over a relational schema is a sentence
$\forall \vec{x}\,(A(\vec{x}) \rightarrow \bigvee_{j < m} \exists \vec{y}_j\,
B_j(\vec{x}_j, \vec{y}_j))$ with one body atom $A$ and $m \ge 1$ head atoms $B_j$, none of
which repeats a variable. An atom is a relation name with one variable at each attribute of
that relation. A variable of a head atom is universally quantified when it occurs in the body
atom and existentially quantified in its own disjunct otherwise.

## Main definitions

* `Cslib.Databases.DisjunctiveIND`: the syntax.
* `Cslib.Databases.DisjunctiveIND.HoldsIn`: satisfaction in a database instance, read as
  "every row of the body relation has a matching row in the relation of some head atom".
* `Cslib.Databases.DisjunctiveIND.ofIND`: an inclusion dependency as a disjunctive inclusion
  dependency with one disjunct.

## Main results

* `Cslib.Databases.DisjunctiveIND.holdsIn_iff_forall_assignment`: over a nonempty set of
  values, satisfaction is the first-order truth condition of the sentence.
* `Cslib.Databases.DisjunctiveIND.holdsIn_ofIND` and
  `Cslib.Databases.DisjunctiveIND.exists_ind_holdsIn_iff`: the disjunctive inclusion
  dependencies with one disjunct are, up to satisfaction in every instance, the inclusion
  dependencies `Cslib.Databases.IND`.

## Implementation notes

* Atoms are written over the attributes of `Cslib.Databases.RelationalSchema`, the schemas of
  `Cslib.Databases.IND`, rather than over argument positions; an injective assignment of
  variables to attributes is an atom without a repeated variable. Constants do not occur.
* Satisfaction is defined on `Cslib.Databases.RelationalSchema.Instance`, whose extents may be
  infinite. The tuple-generating dependencies of `Cslib.Databases.TgdEgdChase` use another
  encoding (natural-number relation names and finite sets of rows of terms), so the one-disjunct
  case is compared with `Cslib.Databases.IND` instead, and its reading as a tuple-generating
  dependency with one body atom and one head atom is the case $m = 1$ of
  `Cslib.Databases.DisjunctiveIND.holdsIn_iff_forall_assignment`.

## References

* [A. Amarilli, M. Benedikt, P. Bourhis and M. Vanden Boom, *Query Answering with Transitive and
  Linear-Ordered Data* (§2)][amarilli2016transitive]
-/

@[expose] public section

namespace Cslib.Databases

variable {S : RelationalSchema} {X V : Type*}

/-- **Disjunctive inclusion dependency.**
Let a relational schema be given: a nonempty finite set of relation names, each with a finite set
of attributes. An atom over the schema with variables from a set $X$ is a relation name $R$
together with a variable of $X$ at each attribute of $R$. A disjunctive inclusion dependency is a
sentence

$$\forall \vec{x}\,\Bigl(A(\vec{x}) \rightarrow \bigvee_{j < m} \exists \vec{y}_j\,
B_j(\vec{x}_j, \vec{y}_j)\Bigr)$$

given by a number $m \ge 1$ of disjuncts, a body atom $A(\vec{x})$ and head atoms $B_j$ for
$j = 0, \ldots, m - 1$, where no variable occurs at two attributes of the same atom. The
variables $\vec{x}$ are those of the body atom. The variables $\vec{x}_j$ of $B_j$ that occur in
the body atom are among $\vec{x}$; the other variables $\vec{y}_j$ of $B_j$ are existentially
quantified in the disjunct of $B_j$.

Source: [A. Amarilli, M. Benedikt, P. Bourhis and M. Vanden Boom, *Query Answering with
Transitive and Linear-Ordered Data* (§2, pp. 2–3)][amarilli2016transitive]. -/
structure DisjunctiveIND (S : RelationalSchema) (X : Type*) where
  /-- The number of head atoms. -/
  m : ℕ
  /-- There is at least one head atom. -/
  one_le_m : 1 ≤ m
  /-- The relation name of the body atom. -/
  body : S.Name
  /-- The variable at each attribute of the body atom; no variable occurs twice. -/
  bodyVars : S.Attr body ↪ X
  /-- The relation name of each head atom. -/
  head : Fin m → S.Name
  /-- The variable at each attribute of each head atom; no variable occurs twice in one atom. -/
  headVars : (j : Fin m) → S.Attr (head j) ↪ X

namespace DisjunctiveIND

/-- **Satisfaction of a disjunctive inclusion dependency.**
Let $I$ be a database instance over a set $V$ of values: for each relation name $R$, a set (empty,
finite or infinite) of rows, each row assigning a value of $V$ to every attribute of $R$. Then
$I$ satisfies the disjunctive inclusion dependency
$\forall \vec{x}\,(A(\vec{x}) \rightarrow \bigvee_{j < m} \exists \vec{y}_j\,
B_j(\vec{x}_j, \vec{y}_j))$ when for every row $t$ of the relation of the body atom $A$ there are
an index $j < m$ and a row $s$ of the relation of the head atom $B_j$ matching $t$: whenever the
variable of $B_j$ at an attribute $p$ is the variable of $A$ at an attribute $q$, the value of $s$
at $p$ equals the value of $t$ at $q$.

Source: [A. Amarilli, M. Benedikt, P. Bourhis and M. Vanden Boom, *Query Answering with
Transitive and Linear-Ordered Data* (§2, pp. 2–3)][amarilli2016transitive]. -/
def HoldsIn (D : DisjunctiveIND S X) (I : S.Instance V) : Prop :=
  ∀ t ∈ I D.body, ∃ j, ∃ s ∈ I (D.head j),
    ∀ (p : S.Attr (D.head j)) (q : S.Attr D.body), D.headVars j p = D.bodyVars q → s p = t q

/-- **Satisfaction as truth of the sentence.**
Let $V$ be a nonempty set of values, $I$ a database instance over $V$, and $D$ a disjunctive
inclusion dependency with variables from $X$, body atom $A$ and head atoms $B_j$, $j < m$. Then
$I$ satisfies $D$ if and only if, for every assignment $\nu : X \to V$ under which the body atom
$A$ reads as a row of $I$, there are an index $j < m$ and an assignment $\mu : X \to V$ that
agrees with $\nu$ on the variables of $A$ and under which $B_j$ reads as a row of $I$. This is the
first-order truth condition of the sentence
$\forall \vec{x}\,(A(\vec{x}) \rightarrow \bigvee_{j < m} \exists \vec{y}_j\,
B_j(\vec{x}_j, \vec{y}_j))$ in $I$ with domain $V$.

Source: derived here; [A. Amarilli, M. Benedikt, P. Bourhis and M. Vanden Boom, *Query Answering
with Transitive and Linear-Ordered Data* (§2, p. 2)][amarilli2016transitive] reads first-order
sentences in sets of facts in the usual way. -/
theorem holdsIn_iff_forall_assignment [Nonempty V] (D : DisjunctiveIND S X)
    (I : S.Instance V) :
    D.HoldsIn I ↔ ∀ ν : X → V, ν ∘ D.bodyVars ∈ I D.body →
      ∃ j, ∃ μ : X → V, (∀ q, μ (D.bodyVars q) = ν (D.bodyVars q)) ∧
        μ ∘ D.headVars j ∈ I (D.head j) := by
  constructor
  · intro h ν hν
    obtain ⟨j, s, hs, hmatch⟩ := h _ hν
    refine ⟨j, Function.extend (D.headVars j) s ν, fun q => ?_, ?_⟩
    · by_cases hq : ∃ p, D.headVars j p = D.bodyVars q
      · obtain ⟨p, hp⟩ := hq
        rw [← hp, (D.headVars j).injective.extend_apply, hmatch p q hp, Function.comp_apply, hp]
      · exact Function.extend_apply' _ _ _ hq
    · rwa [Function.extend_comp (D.headVars j).injective]
  · intro h t ht
    let ν : X → V := Function.extend D.bodyVars t fun _ => Classical.arbitrary V
    have hν : ν ∘ D.bodyVars = t := Function.extend_comp D.bodyVars.injective _ _
    obtain ⟨j, μ, hμ, hμI⟩ := h ν (hν ▸ ht)
    refine ⟨j, μ ∘ D.headVars j, hμI, fun p q hpq => ?_⟩
    rw [Function.comp_apply, hpq, hμ q, ← hν, Function.comp_apply]

/-- **Inclusion dependency as a disjunctive inclusion dependency.**
Let an inclusion dependency $R[A_1, \ldots, A_k] \subseteq T[B_1, \ldots, B_k]$ be given, with
distinct attributes $A_1, \ldots, A_k$ of the relation $R$ and distinct attributes
$B_1, \ldots, B_k$ of the relation $T$. Its disjunctive form is the disjunctive inclusion
dependency with one disjunct whose variables are the attributes of $R$ and the attributes of $T$,
kept apart: the body atom over $R$ carries at each attribute $a$ the variable $a$, and the head
atom over $T$ carries at $B_i$ the variable $A_i$, for $i = 1, \ldots, k$, and at every other
attribute $b$ of $T$ the variable $b$.

Source: derived here; [A. Amarilli, M. Benedikt, P. Bourhis and M. Vanden Boom, *Query Answering
with Transitive and Linear-Ordered Data* (§2, p. 3)][amarilli2016transitive] defines inclusion
dependencies as tuple-generating dependencies with one body atom and one head atom, no atom
repeating a variable. -/
noncomputable def ofIND (d : IND S) : DisjunctiveIND S (S.Attr d.source ⊕ S.Attr d.target) where
  m := 1
  one_le_m := le_rfl
  body := d.source
  bodyVars := Function.Embedding.inl
  head _ := d.target
  headVars _ :=
    { toFun := Function.extend d.rhs (Sum.inl ∘ d.lhs) Sum.inr
      inj' := by
        intro p p' h
        by_cases hp : ∃ i, d.rhs i = p
        · obtain ⟨i, rfl⟩ := hp
          by_cases hp' : ∃ i', d.rhs i' = p'
          · obtain ⟨i', rfl⟩ := hp'
            rw [d.rhs.injective.extend_apply, d.rhs.injective.extend_apply] at h
            exact congrArg d.rhs (d.lhs.injective (Sum.inl_injective h))
          · rw [d.rhs.injective.extend_apply, Function.extend_apply' _ _ _ hp'] at h
            exact absurd h Sum.inl_ne_inr
        · rw [Function.extend_apply' _ _ _ hp] at h
          by_cases hp' : ∃ i', d.rhs i' = p'
          · obtain ⟨i', rfl⟩ := hp'
            rw [d.rhs.injective.extend_apply] at h
            exact absurd h Sum.inr_ne_inl
          · rw [Function.extend_apply' _ _ _ hp'] at h
            exact Sum.inr_injective h }

/-- **Inclusion dependencies are one-disjunct disjunctive inclusion dependencies.**
Let $R[A_1, \ldots, A_k] \subseteq T[B_1, \ldots, B_k]$ be an inclusion dependency, and let $D$ be
the disjunctive inclusion dependency with one disjunct whose variables are the attributes of $R$
and of $T$, kept apart, with body atom over $R$ carrying at each attribute $a$ the variable $a$,
and head atom over $T$ carrying at $B_i$ the variable $A_i$, for $i = 1, \ldots, k$, and at every
other attribute $b$ of $T$ the variable $b$. Then a database instance over any set of values
satisfies the inclusion dependency if and only if it satisfies $D$.

Source: derived here; [A. Amarilli, M. Benedikt, P. Bourhis and M. Vanden Boom, *Query Answering
with Transitive and Linear-Ordered Data* (§2, p. 3)][amarilli2016transitive] presents
disjunctive inclusion dependencies as generalizing inclusion dependencies. -/
theorem holdsIn_ofIND (d : IND S) (I : S.Instance V) : (ofIND d).HoldsIn I ↔ d.HoldsIn I := by
  rw [d.holdsIn_iff_exists_row]
  refine forall₂_congr fun t _ => ⟨?_, ?_⟩
  · rintro ⟨_, s, hs, h⟩
    exact ⟨s, hs, fun i => (h (d.rhs i) (d.lhs i) (d.rhs.injective.extend_apply _ _ i)).symm⟩
  · rintro ⟨s, hs, h⟩
    refine ⟨(0 : Fin 1), s, hs, fun p q hpq => ?_⟩
    by_cases hp : ∃ i, d.rhs i = p
    · obtain ⟨i, rfl⟩ := hp
      change Function.extend d.rhs (Sum.inl ∘ d.lhs) Sum.inr (d.rhs i) = Sum.inl q at hpq
      rw [d.rhs.injective.extend_apply] at hpq
      rw [← Sum.inl_injective hpq]
      exact (h i).symm
    · change Function.extend d.rhs (Sum.inl ∘ d.lhs) Sum.inr p = Sum.inl q at hpq
      rw [Function.extend_apply' _ _ _ hp] at hpq
      exact absurd hpq Sum.inr_ne_inl

/-- **A one-disjunct disjunctive inclusion dependency is an inclusion dependency.**
Let $D$ be a disjunctive inclusion dependency with exactly one disjunct ($m = 1$), whose body atom
is over the relation $A$ and whose head atom is over the relation $B$. Then there is an inclusion
dependency with source relation $A$ and target relation $B$ such that, for every set $V$ of values
and every database instance $I$ over $V$, $I$ satisfies $D$ if and only if $I$ satisfies the
inclusion dependency.

Source: derived here; [A. Amarilli, M. Benedikt, P. Bourhis and M. Vanden Boom, *Query Answering
with Transitive and Linear-Ordered Data* (§2, p. 3)][amarilli2016transitive] defines inclusion
dependencies as tuple-generating dependencies with one body atom and one head atom, no atom
repeating a variable, and presents disjunctive inclusion dependencies as generalizing them. -/
theorem exists_ind_holdsIn_iff (D : DisjunctiveIND S X) (hm : D.m = 1) :
    ∃ d : IND S, d.source = D.body ∧ (∀ j, d.target = D.head j) ∧
      ∀ (V : Type*) (I : S.Instance V), D.HoldsIn I ↔ d.HoldsIn I := by
  let j₀ : Fin D.m := ⟨0, by omega⟩
  have hj : ∀ j, j = j₀ := fun j => Fin.ext (by omega)
  -- The attributes of the head atom whose variable occurs in the body atom.
  obtain ⟨k, ⟨e⟩⟩ :=
    Finite.exists_equiv_fin {p : S.Attr (D.head j₀) // D.headVars j₀ p ∈ Set.range D.bodyVars}
  let back := (Equiv.ofInjective D.bodyVars D.bodyVars.injective).symm
  let rhs : Fin k ↪ S.Attr (D.head j₀) := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hrhs : ∀ i, D.headVars j₀ (rhs i) ∈ Set.range D.bodyVars := fun i => (e.symm i).2
  let lhs : Fin k ↪ S.Attr D.body :=
    { toFun := fun i => back ⟨_, hrhs i⟩
      inj' := fun i i' h => rhs.injective ((D.headVars j₀).injective (by
        simpa using congrArg Subtype.val (back.injective h))) }
  have hlhs : ∀ i, D.bodyVars (lhs i) = D.headVars j₀ (rhs i) := fun i =>
    Equiv.apply_ofInjective_symm D.bodyVars.injective ⟨_, hrhs i⟩
  refine ⟨⟨D.body, D.head j₀, k, lhs, rhs⟩, rfl, fun j => by rw [hj j], fun V I => ?_⟩
  rw [IND.holdsIn_iff_exists_row]
  refine forall₂_congr fun t _ => ⟨?_, ?_⟩
  · rintro ⟨j, s, hs, h⟩
    obtain rfl := hj j
    exact ⟨s, hs, fun i => (h (rhs i) (lhs i) (hlhs i).symm).symm⟩
  · rintro ⟨s, hs, h⟩
    refine ⟨j₀, s, hs, fun p q hpq => ?_⟩
    have hp : D.headVars j₀ p ∈ Set.range D.bodyVars := ⟨q, hpq.symm⟩
    have hp' : rhs (e ⟨p, hp⟩) = p := by simp [rhs]
    have hq : lhs (e ⟨p, hp⟩) = q :=
      D.bodyVars.injective (by rw [hlhs, hp', hpq])
    rw [← hp', ← hq]
    exact (h _).symm

end DisjunctiveIND

end Cslib.Databases
