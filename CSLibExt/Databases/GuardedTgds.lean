/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.TgdEgdChase
import CSLibExt.Databases.ConjunctiveQueryCores
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Order.SuccPred.Nat

/-!
# Guarded and weakly guarded tuple-generating dependencies

Guardedness of tuple-generating dependencies, the positions affected by a set of them, weak
guardedness, and the entailment of Boolean conjunctive queries under tuple-generating
dependencies, for the dependencies, databases and restricted chase of
`CSLibExt.Databases.TgdEgdChase`.

A Boolean conjunctive query is a list of atoms, each a relation name with a list of variables and
constants. An instance assigns to each relation name a possibly infinite set of rows of constants
and labelled nulls (`ℕ → Set (List Term)`), and relation names carry no fixed arity. A position
is a pair `(r, i)` of a relation name `r` and an argument index `i`, counted from `0`.

## Main definitions

* `TGD.IsGuarded`: some body atom contains every variable of the body.
* `IsAffected`: the positions affected with respect to a set of dependencies, the least set closed
  under the two rules of the source.
* `TGD.IsWeaklyGuarded`, `IsWeaklyGuardedSet`: some body atom contains every body variable all of
  whose body occurrences are at affected positions; a set is weakly guarded when each of its
  dependencies is weakly guarded with respect to it.
* `Entails`: a Boolean conjunctive query holds in every instance that contains a database and
  satisfies a set of dependencies.

## Main results

* `isWeaklyGuardedSet_of_forall_isGuarded`: every set of guarded dependencies is weakly guarded.
* `isAffected_of_null_mem_chase`: in every finite or infinite restricted chase sequence of a
  database without labelled nulls, every labelled null sits at an affected position.
* `entails_iff_chase`: entailment holds exactly when the query holds in the last stage of a
  successful finite chase sequence, or in the union of the stages of a fair infinite one.

## Implementation notes

* The chase is `chase tgds ∅`: tuple-generating dependencies alone, as in the source.
* `Entails` takes any database of `CSLibExt.Databases.TgdEgdChase`, whose rows may also contain
  labelled nulls; an instance contains it when each of its rows is a row of the instance, nulls
  included. The source's databases contain constants only, and so does the database of
  `isAffected_of_null_mem_chase`.
* The proof of `entails_iff_chase` maps each stage of a chase sequence homomorphically into a
  given model, extending the map at each step by the head match that the model provides; a fair
  infinite sequence satisfies a dependency in the union of its stages because each body match
  lies in one stage and its trigger, once inactive, has its head satisfied.

## References

* [A. Calì, G. Gottlob and M. Kifer, *Taming the Infinite Chase: Query Answering under
  Expressive Relational Constraints* (Definitions 2.1–2.3, 2.8, 3.1, 3.2 and 3.4,
  Theorem 2.10)][cali2013tamingv2]
-/

@[expose] public section

namespace Cslib.Databases.TgdEgdChase

open Cslib.Databases.ConjunctiveQueries.WithConstants (Term)

/-! ### Guarded dependencies, affected positions and weak guardedness -/

/-- **Guarded tuple-generating dependency.** A tuple-generating dependency $\sigma$ has a body and
a head, each a list of atoms, where an atom is a relation name applied to a list of variables and
constants; the universally quantified variables of $\sigma$ are the variables of its body. Then
$\sigma$ is *guarded* when some body atom, a guard, contains every universally quantified
variable of $\sigma$. A dependency with an empty body has no guard and is not guarded.

Source: [A. Calì, G. Gottlob and M. Kifer, *Taming the Infinite Chase: Query Answering under
Expressive Relational Constraints* (Definition 3.1)][cali2013tamingv2]. -/
def TGD.IsGuarded (T : TGD) : Prop :=
  ∃ g ∈ T.body, ∀ v ∈ T.univVars, Term.var v ∈ g.2

/-- **Affected positions.** Let $\Sigma$ be a set of tuple-generating dependencies, each with a
body and a head that are lists of atoms, an atom being a relation name applied to a list of
variables and constants. A position is a pair $(r, i)$ of a relation name $r$ and an index $i$,
counted from $0$, into the argument list of an atom of relation $r$; relation names carry no
fixed arity. The positions *affected* with respect to $\Sigma$ form the least set $A$ of
positions such that, for every $\sigma \in \Sigma$ and every head atom of $\sigma$ with
relation name $r$ whose argument at index $i$ is a variable $x$:

- if $x$ does not occur in the body of $\sigma$, that is, $x$ is existentially quantified, then
  $(r, i) \in A$;
- if $x$ occurs in the body of $\sigma$, and $(p, j) \in A$ for every body atom of $\sigma$
  with relation name $p$ whose argument at index $j$ is $x$, then $(r, i) \in A$.

Source: [A. Calì, G. Gottlob and M. Kifer, *Taming the Infinite Chase: Query Answering under
Expressive Relational Constraints* (Definition 3.2)][cali2013tamingv2], which is stated there
for relation names of fixed arity, with argument positions numbered from $1$. -/
inductive IsAffected (tgds : Set TGD) : ℕ × ℕ → Prop
  /-- An existentially quantified head variable makes its position affected. -/
  | exVar {T : TGD} {b : Atom} {i y : ℕ} :
      T ∈ tgds → b ∈ T.head → b.2[i]? = some (Term.var y) → y ∈ T.exVars →
      IsAffected tgds (b.1, i)
  /-- A head variable that occurs in the body only at affected positions makes its position
  affected. -/
  | univVar {T : TGD} {b : Atom} {i y : ℕ} :
      T ∈ tgds → b ∈ T.head → b.2[i]? = some (Term.var y) → y ∈ T.univVars →
      (∀ a ∈ T.body, ∀ j, a.2[j]? = some (Term.var y) → IsAffected tgds (a.1, j)) →
      IsAffected tgds (b.1, i)

/-- **Weakly guarded tuple-generating dependency.** Let $\Sigma$ be a set of tuple-generating
dependencies and $\sigma$ a tuple-generating dependency; each has a body and a head that are
lists of atoms, an atom being a relation name applied to a list of variables and constants, and
the universally quantified variables of $\sigma$ are the variables of its body. A position is a
pair $(r, i)$ of a relation name $r$ and an argument index $i$, counted from $0$. The positions
affected with respect to $\Sigma$ form the least set $A$ of positions that contains the position
of every head argument of a dependency of $\Sigma$ that is a variable not occurring in its body,
and the position of every head argument of a dependency of $\Sigma$ that is a variable occurring
in its body, and only at positions of $A$. Then $\sigma$ is *weakly guarded* with respect to
$\Sigma$ when some body atom of $\sigma$, a weak guard, contains every universally quantified
variable $x$ of $\sigma$ such that $(p, j) \in A$ for every body atom of $\sigma$ with relation
name $p$ whose argument at index $j$ is $x$. A dependency with an empty body is not weakly
guarded.

Source: [A. Calì, G. Gottlob and M. Kifer, *Taming the Infinite Chase: Query Answering under
Expressive Relational Constraints* (Definition 3.4)][cali2013tamingv2], which is stated there
for $\sigma \in \Sigma$. -/
def TGD.IsWeaklyGuarded (T : TGD) (tgds : Set TGD) : Prop :=
  ∃ g ∈ T.body, ∀ v ∈ T.univVars,
    (∀ a ∈ T.body, ∀ j, a.2[j]? = some (Term.var v) → IsAffected tgds (a.1, j)) →
      Term.var v ∈ g.2

/-- **Weakly guarded set of tuple-generating dependencies.** Let $\Sigma$ be a set of
tuple-generating dependencies, each with a body and a head that are lists of atoms, an atom being
a relation name applied to a list of variables and constants. A position is a pair $(r, i)$ of a
relation name $r$ and an argument index $i$, counted from $0$. The positions affected with
respect to $\Sigma$ form the least set $A$ of positions that contains the position of every head
argument of a dependency of $\Sigma$ that is a variable not occurring in its body, and the
position of every head argument of a dependency of $\Sigma$ that is a variable occurring in its
body, and only at positions of $A$. Then $\Sigma$ is *weakly guarded* when every
$\sigma \in \Sigma$ has a body atom that contains every variable $x$ of the body of $\sigma$
such that $(p, j) \in A$ for every body atom of $\sigma$ with relation name $p$ whose argument
at index $j$ is $x$. The empty set is weakly guarded, and a set containing a dependency with an
empty body is not.

Source: [A. Calì, G. Gottlob and M. Kifer, *Taming the Infinite Chase: Query Answering under
Expressive Relational Constraints* (Definition 3.4)][cali2013tamingv2]. -/
def IsWeaklyGuardedSet (tgds : Set TGD) : Prop :=
  ∀ T ∈ tgds, T.IsWeaklyGuarded tgds

theorem TGD.IsGuarded.isWeaklyGuarded {T : TGD} (hT : T.IsGuarded) (tgds : Set TGD) :
    T.IsWeaklyGuarded tgds := by
  obtain ⟨g, hg, hall⟩ := hT
  exact ⟨g, hg, fun v hv _ => hall v hv⟩

/-- **Every guarded set of tuple-generating dependencies is weakly guarded.** Let $\Sigma$ be a
set of tuple-generating dependencies, each with a body and a head that are lists of atoms, an
atom being a relation name applied to a list of variables and constants, and suppose that every
dependency of $\Sigma$ is guarded: some body atom contains every variable of its body. Then
$\Sigma$ is weakly guarded: every $\sigma \in \Sigma$ has a body atom that contains every
variable of the body of $\sigma$ all of whose body occurrences are at positions affected with
respect to $\Sigma$. Here a position is a pair $(r, i)$ of a relation name $r$ and an argument
index $i$, counted from $0$, and the affected positions form the least set $A$ of positions that
contains the position of every head argument of a dependency of $\Sigma$ that is a variable not
occurring in its body, and the position of every head argument of a dependency of $\Sigma$ that
is a variable occurring in its body, and only at positions of $A$.

Source: [A. Calì, G. Gottlob and M. Kifer, *Taming the Infinite Chase: Query Answering under
Expressive Relational Constraints* (Section 1, p. 3)][cali2013tamingv2]. -/
theorem isWeaklyGuardedSet_of_forall_isGuarded {tgds : Set TGD}
    (h : ∀ T ∈ tgds, T.IsGuarded) : IsWeaklyGuardedSet tgds :=
  fun T hT => (h T hT).isWeaklyGuarded tgds

/-! ### Entailment of Boolean conjunctive queries -/

/-- **Entailment of a Boolean conjunctive query under tuple-generating dependencies.** An atom is a
relation name applied to a list of variables and constants. Let $\Sigma$ be a set of
tuple-generating dependencies, each with a body and a head that are lists of atoms; let $D$ be a
database, which assigns to each relation name a finite set of rows, each a list of constants and
labelled nulls; and let $Q$ be a Boolean conjunctive query, given as a list of atoms. An instance
assigns to each relation name a possibly infinite set of such rows; relation names carry no fixed
arity. An assignment maps variables to constants and labelled nulls, and is applied to an atom
argument by argument, fixing constants. A dependency of $\Sigma$ holds in an instance $M$ when
every assignment that maps each body atom to a row of $M$ of the same relation agrees, on the
body variables, with an assignment that maps each head atom to a row of $M$ of the same relation.
The query $Q$ holds in $M$ when some assignment maps each atom of $Q$ to a row of $M$ of the same
relation. Then $D \cup \Sigma \models Q$ when $Q$ holds in every instance $M$, finite or
infinite, that contains $D$, that is, every row of $D$ is a row of $M$ of the same relation, and
in which every dependency of $\Sigma$ holds.

Source: [A. Calì, G. Gottlob and M. Kifer, *Taming the Infinite Chase: Query Answering under
Expressive Relational Constraints* (Definitions 2.1, 2.2 and 2.3, and Section 2.3,
p. 7)][cali2013tamingv2], which is stated there for databases of constants. -/
def Entails (tgds : Set TGD) (D : ChaseDB) (Q : List Atom) : Prop :=
  ∀ M : ℕ → Set (List Term), (∀ r, ∀ row ∈ D r, row ∈ M r) →
    (∀ T ∈ tgds, ∀ σ : Match, (∀ a ∈ T.body, a.2.map (Term.subst σ) ∈ M a.1) →
      ∃ τ : Match, AgreesOn σ τ T.univVars ∧ ∀ b ∈ T.head, b.2.map (Term.subst τ) ∈ M b.1) →
    ∃ σ : Match, ∀ a ∈ Q, a.2.map (Term.subst σ) ∈ M a.1

/-! ### The chase -/

section Chase

variable {tgds : Set TGD} {egds : Set EGD}

/-- Every dependency of `tgds` holds in the instance `M`. -/
private def Models (tgds : Set TGD) (M : ℕ → Set (List Term)) : Prop :=
  ∀ T ∈ tgds, ∀ σ : Match, (∀ a ∈ T.body, a.2.map (Term.subst σ) ∈ M a.1) →
    ∃ τ : Match, AgreesOn σ τ T.univVars ∧ ∀ b ∈ T.head, b.2.map (Term.subst τ) ∈ M b.1

/-- Substituting by `σ` and then by `g` is substituting by `v ↦ (σ v).subst g`, on lists. -/
private theorem map_subst_map_subst (σ g : ℕ → Term) (l : List Term) :
    (l.map (Term.subst σ)).map (Term.subst g) = l.map (Term.subst fun v => (σ v).subst g) := by
  rw [List.map_map]
  exact List.map_congr_left fun t _ => Term.subst_subst σ g t

/-- Membership in a database with added facts. -/
private theorem mem_addFacts {I : ChaseDB} {facts : List (ℕ × List Term)} {r : ℕ}
    {row : List Term} : row ∈ addFacts I facts r ↔ row ∈ I r ∨ (r, row) ∈ facts := by
  simp only [addFacts, Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro (h | ⟨⟨r', row'⟩, ⟨hf, rfl⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr hf
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨(r, row), ⟨h, rfl⟩, rfl⟩

/-- The data of a tuple-generating chase step. -/
private theorem tgdStep_data {T : TGD} {σ : Match} {I J : ChaseDB}
    (h : (chase tgds egds).1.tgdStep T σ I J) :
    T ∈ tgds ∧ (∀ a ∈ T.body, a.2.map (Term.subst σ) ∈ I a.1) ∧
      ∃ τ : Match, AgreesOn σ τ T.univVars ∧
        (∀ y ∈ T.exVars, ∃ n : ℕ, τ y = Term.var n ∧ ¬occurs (Term.var n) I) ∧
        (∀ y₁ ∈ T.exVars, ∀ y₂ ∈ T.exVars, y₁ ≠ y₂ → τ y₁ ≠ τ y₂) ∧
        J = addFacts I (T.head.map fun b => (b.1, b.2.map (Term.subst τ))) := by
  rw [(chase tgds egds).2.2.2.1] at h
  obtain ⟨hT, -, -, htrig, -, τ, hag, hfr, hdis, hJ⟩ := h
  rw [(chase tgds egds).2.1] at htrig
  exact ⟨hT, htrig.2, τ, hag, hfr, hdis, hJ⟩

/-- A tuple-generating step only adds rows. -/
private theorem subset_of_tgdStep {T : TGD} {σ : Match} {I J : ChaseDB}
    (h : (chase tgds egds).1.tgdStep T σ I J) (r : ℕ) : I r ⊆ J r := by
  obtain ⟨-, -, τ, -, -, -, rfl⟩ := tgdStep_data h
  exact Finset.subset_union_left

/-- A head variable of a dependency that is not a body variable is existentially quantified. -/
private theorem mem_exVars {T : TGD} {b : Atom} {i y : ℕ} (hb : b ∈ T.head)
    (hi : b.2[i]? = some (Term.var y)) (hy : y ∉ T.univVars) : y ∈ T.exVars := by
  simp only [TGD.exVars, List.mem_filter, decide_eq_true_eq]
  refine ⟨List.mem_flatMap.2 ⟨b, hb, List.mem_flatMap.2 ⟨Term.var y, List.mem_of_getElem? hi,
    by simp [Cslib.Databases.ConjunctiveQueries.WithConstants.Term.vars]⟩⟩, hy⟩

/-- A body variable of a dependency occurs in a body atom. -/
private theorem exists_mem_body_of_mem_univVars {T : TGD} {y : ℕ} (hy : y ∈ T.univVars) :
    ∃ a ∈ T.body, Term.var y ∈ a.2 := by
  obtain ⟨a, ha, hya⟩ := List.mem_flatMap.1 hy
  obtain ⟨t, ht, hyt⟩ := List.mem_flatMap.1 hya
  cases t with
  | var w =>
    simp only [Cslib.Databases.ConjunctiveQueries.WithConstants.Term.vars,
      List.mem_singleton] at hyt
    exact ⟨a, ha, hyt ▸ ht⟩
  | const c =>
    simp [Cslib.Databases.ConjunctiveQueries.WithConstants.Term.vars] at hyt

/-- A tuple-generating step keeps every labelled null at an affected position. -/
private theorem isAffected_of_tgdStep {T : TGD} {σ : Match} {I J : ChaseDB}
    (h : (chase tgds egds).1.tgdStep T σ I J)
    (hI : ∀ r, ∀ row ∈ I r, ∀ i n, row[i]? = some (Term.var n) → IsAffected tgds (r, i)) :
    ∀ r, ∀ row ∈ J r, ∀ i n, row[i]? = some (Term.var n) → IsAffected tgds (r, i) := by
  obtain ⟨hT, htrig, τ, hag, -, -, rfl⟩ := tgdStep_data h
  intro r row hrow i n hn
  rcases mem_addFacts.1 hrow with hrow | hrow
  · exact hI r row hrow i n hn
  · obtain ⟨b, hb, hbr⟩ := List.mem_map.1 hrow
    simp only [Prod.mk.injEq] at hbr
    obtain ⟨rfl, rfl⟩ := hbr
    rw [List.getElem?_map, Option.map_eq_some_iff] at hn
    obtain ⟨t, ht, htn⟩ := hn
    cases t with
    | const c => simp [Term.subst] at htn
    | var y =>
      by_cases hy : y ∈ T.univVars
      · refine IsAffected.univVar hT hb ht hy fun a ha j hj => hI a.1 _ (htrig a ha) j n ?_
        rw [List.getElem?_map, hj]
        simp only [Option.map_some, Term.subst] at htn ⊢
        rw [hag y hy, htn]
      · exact IsAffected.exVar hT hb ht (mem_exVars hb ht hy)

/-- A tuple-generating step of the chase extends a homomorphism into a model of the
dependencies. -/
private theorem exists_hom_of_tgdStep {T : TGD} {σ : Match} {I J : ChaseDB}
    (h : (chase tgds egds).1.tgdStep T σ I J) {M : ℕ → Set (List Term)} (hM : Models tgds M)
    (g : ℕ → Term) (hg : ∀ r, ∀ row ∈ I r, row.map (Term.subst g) ∈ M r) :
    ∃ g' : ℕ → Term, ∀ r, ∀ row ∈ J r, row.map (Term.subst g') ∈ M r := by
  classical
  obtain ⟨hT, htrig, τ, hag, hfr, hdis, rfl⟩ := tgdStep_data h
  have hbody : ∀ a ∈ T.body, a.2.map (Term.subst fun v => (σ v).subst g) ∈ M a.1 := by
    intro a ha
    rw [← map_subst_map_subst]
    exact hg a.1 _ (htrig a ha)
  obtain ⟨τ', hag', hhead'⟩ := hM T hT _ hbody
  let g' : ℕ → Term := fun n =>
    if hn : ∃ y ∈ T.exVars, τ y = Term.var n then τ' hn.choose else g n
  -- `g'` agrees with `g` on the terms of `I`.
  have hold : ∀ r, ∀ row ∈ I r, ∀ t ∈ row, t.subst g' = t.subst g := by
    intro r row hrow t ht
    cases t with
    | const c => rfl
    | var n =>
      have hn : ¬∃ y ∈ T.exVars, τ y = Term.var n := by
        rintro ⟨y, hy, hτy⟩
        obtain ⟨m, hm, hocc⟩ := hfr y hy
        rw [hτy] at hm
        cases hm
        exact hocc ⟨r, row, hrow, ht⟩
      change g' n = g n
      simp only [g']
      exact dite_eq_right hn
  -- On the head, `g'` composed with `τ` is `τ'`.
  have hnew : ∀ b ∈ T.head, ∀ t ∈ b.2, (t.subst τ).subst g' = t.subst τ' := by
    intro b hb t ht
    cases t with
    | const c => rfl
    | var y =>
      by_cases hy : y ∈ T.univVars
      · obtain ⟨a, ha, hya⟩ := exists_mem_body_of_mem_univVars hy
        have hσ : (σ y).subst g' = (σ y).subst g :=
          hold a.1 _ (htrig a ha) (σ y) (List.mem_map.2 ⟨Term.var y, hya, rfl⟩)
        change (τ y).subst g' = τ' y
        rw [← hag y hy, hσ]
        exact hag' y hy
      · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ht
        have hyex := mem_exVars hb hi hy
        obtain ⟨m, hm, -⟩ := hfr y hyex
        have hex : ∃ y' ∈ T.exVars, τ y' = Term.var m := ⟨y, hyex, hm⟩
        have hchoose : hex.choose = y := by
          by_contra hne
          exact hdis _ hex.choose_spec.1 _ hyex hne (hex.choose_spec.2.trans hm.symm)
        change (τ y).subst g' = τ' y
        rw [hm]
        change g' m = τ' y
        simp only [g']
        rw [dite_eq_left hex, hchoose]
  refine ⟨g', fun r row hrow => ?_⟩
  rcases mem_addFacts.1 hrow with hrow | hrow
  · rw [List.map_congr_left (hold r row hrow)]
    exact hg r row hrow
  · obtain ⟨b, hb, hbr⟩ := List.mem_map.1 hrow
    simp only [Prod.mk.injEq] at hbr
    obtain ⟨rfl, rfl⟩ := hbr
    have hmap : (b.2.map (Term.subst τ)).map (Term.subst g') = b.2.map (Term.subst τ') := by
      rw [List.map_map]
      exact List.map_congr_left fun t ht => hnew b hb t ht
    rw [hmap]
    exact hhead' b hb

/-- Stages of a sequence of tuple-generating steps grow. -/
private theorem subset_of_steps {f : ℕ → ChaseDB} {n : ℕ}
    (hstep : ∀ i < n, ∃ T σ, (chase tgds egds).1.tgdStep T σ (f i) (f (i + 1)))
    {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) (r : ℕ) : f i r ⊆ f j r :=
  monotoneOn_of_le_succ (f := fun k => f k r) Set.ordConnected_Iic
    (fun a _ _ ha => by
      obtain ⟨T, σ, h⟩ := hstep a (Order.succ_le_iff.1 ha)
      exact subset_of_tgdStep h r) (hij.trans hjn) hjn hij

/-- Along a sequence of tuple-generating steps from an instance whose labelled nulls sit at
affected positions, every stage keeps its labelled nulls at affected positions. -/
private theorem isAffected_of_steps {f : ℕ → ChaseDB} {n : ℕ}
    (hstep : ∀ i < n, ∃ T σ, (chase tgds egds).1.tgdStep T σ (f i) (f (i + 1)))
    (h0 : ∀ r, ∀ row ∈ f 0 r, ∀ i m, row[i]? = some (Term.var m) → IsAffected tgds (r, i))
    {k : ℕ} (hk : k ≤ n) :
    ∀ r, ∀ row ∈ f k r, ∀ i m, row[i]? = some (Term.var m) → IsAffected tgds (r, i) := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    obtain ⟨T, σ, h⟩ := hstep k (by omega)
    exact isAffected_of_tgdStep h (ih (by omega))

/-- Along a sequence of tuple-generating steps, every stage maps homomorphically into each model
of the dependencies that contains the first stage. -/
private theorem exists_hom_of_steps {f : ℕ → ChaseDB} {n : ℕ}
    (hstep : ∀ i < n, ∃ T σ, (chase tgds egds).1.tgdStep T σ (f i) (f (i + 1)))
    {M : ℕ → Set (List Term)} (hM : Models tgds M) (h0 : ∀ r, ∀ row ∈ f 0 r, row ∈ M r)
    {k : ℕ} (hk : k ≤ n) :
    ∃ g : ℕ → Term, ∀ r, ∀ row ∈ f k r, row.map (Term.subst g) ∈ M r := by
  induction k with
  | zero =>
    refine ⟨Term.var, fun r row hrow => ?_⟩
    rw [List.map_congr_left fun t _ => Term.subst_var t, List.map_id']
    exact h0 r row hrow
  | succ k ih =>
    obtain ⟨T, σ, h⟩ := hstep k (by omega)
    obtain ⟨g, hg⟩ := ih (by omega)
    exact exists_hom_of_tgdStep h hM g hg

/-- A finite list of conditions, each eventually true and staying true, holds at one stage. -/
private theorem exists_stage {α : Type*} (l : List α) (P : α → ℕ → Prop)
    (hP : ∀ a i j, i ≤ j → P a i → P a j) (h : ∀ a ∈ l, ∃ i, P a i) :
    ∃ k, ∀ a ∈ l, P a k := by
  classical
  obtain ⟨k, hk⟩ := Directed.exists_mem_subset_of_finset_subset_biUnion
    (f := fun i => {a | P a i}) (Monotone.directed_le fun i j hij a hi => hP a i j hij hi)
    (s := l.toFinset) fun a ha => Set.mem_iUnion.2 (h a (by simpa using ha))
  exact ⟨k, fun a ha => hk (by simpa using ha)⟩

/-- A homomorphism into an instance carries the truth of a Boolean conjunctive query. -/
private theorem holds_of_hom {Q : List Atom} {I : ChaseDB} {M : ℕ → Set (List Term)}
    {σ : Match} (hσ : ∀ a ∈ Q, a.2.map (Term.subst σ) ∈ I a.1) {g : ℕ → Term}
    (hg : ∀ r, ∀ row ∈ I r, row.map (Term.subst g) ∈ M r) :
    ∃ σ' : Match, ∀ a ∈ Q, a.2.map (Term.subst σ') ∈ M a.1 := by
  refine ⟨fun v => (σ v).subst g, fun a ha => ?_⟩
  rw [← map_subst_map_subst]
  exact hg a.1 _ (hσ a ha)

/-- The steps of a finite chase sequence for tuple-generating dependencies alone. -/
private theorem finSeq_steps {D : ChaseDB} {s : FinChaseData}
    (hs : (chase tgds ∅).1.finSeq D s) :
    s.sets 0 = D ∧
      ∀ i < s.length, ∃ T σ, (chase tgds ∅).1.tgdStep T σ (s.sets i) (s.sets (i + 1)) := by
  rw [(chase tgds ∅).2.2.2.2.2.2.2.2.2.1] at hs
  obtain ⟨h0, -, -, hsteps, -⟩ := hs
  refine ⟨h0, fun i hi => ?_⟩
  rcases hsteps i hi with h | ⟨E, σ, J, hE, -⟩
  · exact h
  · rw [(chase tgds ∅).2.2.2.2.2.2.1] at hE
    exact absurd hE.1 (Set.notMem_empty E)

/-- The steps of an infinite chase sequence for tuple-generating dependencies alone. -/
private theorem infSeq_steps {D : ChaseDB} {s : InfChaseData}
    (hs : (chase tgds ∅).1.infSeq D s) :
    s.sets 0 = D ∧ ∀ i, ∃ T σ, (chase tgds ∅).1.tgdStep T σ (s.sets i) (s.sets (i + 1)) := by
  rw [(chase tgds ∅).2.2.2.2.2.2.2.2.2.2.2.1] at hs
  obtain ⟨h0, -, -, hsteps⟩ := hs
  refine ⟨h0, fun i => ?_⟩
  rcases hsteps i with ⟨T, σ, -, h⟩ | ⟨E, σ, J, -, hE, -⟩
  · exact ⟨T, σ, h⟩
  · rw [(chase tgds ∅).2.2.2.2.2.2.1] at hE
    exact absurd hE.1 (Set.notMem_empty E)

/-- The last stage of a successful finite chase sequence is a model of the dependencies. -/
private theorem models_of_successful {D : ChaseDB} {s : FinChaseData}
    (hs : (chase tgds ∅).1.successful D s) :
    Models tgds fun r => (s.sets s.length r : Set (List Term)) := by
  rw [(chase tgds ∅).2.2.2.2.2.2.2.2.2.2.1] at hs
  obtain ⟨hfin, J, hJ, hsat, -⟩ := hs
  rw [(chase tgds ∅).2.2.2.2.2.2.2.2.2.1] at hfin
  obtain ⟨-, -, -, -, hout⟩ := hfin
  rcases hout with ⟨K, hK, rfl⟩ | ⟨hnone, -⟩
  · rw [hJ] at hK
    cases hK
    intro T hT σ hσ
    have hsatT := hsat T hT
    rw [(chase tgds ∅).2.2.2.2.2.2.2.1] at hsatT
    exact hsatT σ hσ
  · rw [hJ] at hnone
    cases hnone

/-- The union of the stages of a fair infinite chase sequence is a model of the
dependencies. -/
private theorem models_of_fair {D : ChaseDB} {s : InfChaseData}
    (hs : (chase tgds ∅).1.fair D s) :
    Models tgds fun r => ⋃ i, (s.sets i r : Set (List Term)) := by
  have hseq := hs
  rw [(chase tgds ∅).2.2.2.2.2.2.2.2.2.2.2.2] at hseq
  obtain ⟨hinf, hfair, -⟩ := hseq
  obtain ⟨-, hsteps⟩ := infSeq_steps hinf
  have hmono : ∀ i j, i ≤ j → ∀ r, s.sets i r ⊆ s.sets j r := fun i j hij r =>
    subset_of_steps (n := j) (fun k _ => hsteps k) hij le_rfl r
  intro T hT σ hσ
  obtain ⟨k, hk⟩ := exists_stage T.body (fun a i => a.2.map (Term.subst σ) ∈ s.sets i a.1)
    (fun a i j hij hi => hmono i j hij a.1 hi) fun a ha => Set.mem_iUnion.1 (hσ a ha)
  -- At any stage from `k` on, the match is a trigger, and once inactive its head holds.
  have htrig : ∀ j, k ≤ j → (chase tgds ∅).1.tgdTrigger T σ (s.sets j) := by
    intro j hkj
    rw [(chase tgds ∅).2.1]
    exact ⟨hT, fun a ha => hmono k j hkj a.1 (hk a ha)⟩
  have hhead : ∀ j, k ≤ j → ¬(chase tgds ∅).1.tgdActive T σ (s.sets j) →
      ∃ τ : Match, AgreesOn σ τ T.univVars ∧
        ∀ b ∈ T.head, b.2.map (Term.subst τ) ∈ ⋃ i, (s.sets i b.1 : Set (List Term)) := by
    intro j hkj hact
    rw [(chase tgds ∅).2.2.1] at hact
    by_contra hno
    refine hact ⟨htrig j hkj, ?_⟩
    rintro ⟨τ, hag, hτ⟩
    exact hno ⟨τ, hag, fun b hb => Set.mem_iUnion.2 ⟨j, hτ b hb⟩⟩
  by_cases hact : (chase tgds ∅).1.tgdActive T σ (s.sets k)
  · obtain ⟨j, hkj, hj⟩ := hfair k T σ hact
    exact hhead j hkj hj
  · exact hhead k le_rfl hact

end Chase

/-! ### Main results -/

/-- **Labelled nulls of the chase sit at affected positions.** Let $\Sigma$ be a set of
tuple-generating dependencies, each with a body and a head that are lists of atoms, an atom
being a relation name applied to a list of variables and constants, and let $D$ be a database
without labelled nulls: it assigns to each relation name a finite set of rows, each a list of
constants. Consider a restricted chase sequence $D = B_0, B_1, \dots$ of $D$ by $\Sigma$ alone,
with no equality-generating dependencies: each stage assigns to each relation name a finite set of
rows of constants and labelled nulls, only finitely many relation names have rows, and each step
applies an active trigger of a dependency of $\Sigma$, an assignment of constants and labelled
nulls to variables, fixing constants, that maps each body atom to a row of the stage of the same
relation while no assignment agreeing with it on the body variables maps each head atom to such a
row, by adding the head atoms, with distinct labelled nulls not occurring in the stage for the
variables of the head that do not occur in the body. Then, in every stage of every finite such
sequence, up to its length, and in every stage of every infinite one, each labelled null that is
the argument at index $i$, counted from $0$, of a row of relation $r$ sits at a position $(r, i)$
affected with respect to $\Sigma$. The affected positions form the least set $A$ of such pairs
that contains the position of every head argument of a dependency of $\Sigma$ that is a variable
not occurring in its body, and the position of every head argument of a dependency of $\Sigma$
that is a variable occurring in its body, and only at positions of $A$.

Source: [A. Calì, G. Gottlob and M. Kifer, *Taming the Infinite Chase: Query Answering under
Expressive Relational Constraints* (Section 3, p. 12)][cali2013tamingv2], which states it for
the chase of a database as defined there; derived here for every finite or infinite restricted
chase sequence. -/
theorem isAffected_of_null_mem_chase (tgds : Set TGD) (D : ChaseDB)
    (hD : ∀ r, ∀ row ∈ D r, ∀ n, Term.var n ∉ row) :
    (∀ s : FinChaseData, (chase tgds ∅).1.finSeq D s → ∀ k ≤ s.length, ∀ r, ∀ row ∈ s.sets k r,
      ∀ i n, row[i]? = some (Term.var n) → IsAffected tgds (r, i)) ∧
    (∀ s : InfChaseData, (chase tgds ∅).1.infSeq D s → ∀ k r, ∀ row ∈ s.sets k r,
      ∀ i n, row[i]? = some (Term.var n) → IsAffected tgds (r, i)) := by
  have h0 : ∀ f : ℕ → ChaseDB, f 0 = D → ∀ r, ∀ row ∈ f 0 r, ∀ i n,
      row[i]? = some (Term.var n) → IsAffected tgds (r, i) := by
    rintro f rfl r row hrow i n hn
    exact absurd (List.mem_of_getElem? hn) (hD r row hrow n)
  constructor
  · intro s hs k hk
    obtain ⟨hs0, hsteps⟩ := finSeq_steps hs
    exact isAffected_of_steps hsteps (h0 _ hs0) hk
  · intro s hs k
    obtain ⟨hs0, hsteps⟩ := infSeq_steps hs
    exact isAffected_of_steps (n := k) (fun i _ => hsteps i) (h0 _ hs0) le_rfl

/-- **Entailment and the restricted chase.** An atom is a relation name applied to a list of
variables and constants. Let $\Sigma$ be a set of tuple-generating dependencies, each with a body
and a head that are lists of atoms; let $D$ be a database, which assigns to each relation name a
finite set of rows of constants and labelled nulls; and let $Q$ be a Boolean conjunctive query,
given as a list of atoms. Write $D \cup \Sigma \models Q$ when $Q$ holds in every finite or
infinite instance that contains $D$ and in which every dependency of $\Sigma$ holds. Consider
restricted chase sequences of $D$ by $\Sigma$ alone, with no equality-generating dependencies.
Then:

- for every successful finite chase sequence, which ends in a stage where every dependency of
  $\Sigma$ holds, $D \cup \Sigma \models Q$ if and only if some assignment maps each atom of $Q$
  to a row of the last stage of the same relation;
- for every infinite chase sequence in which each trigger that is active at some stage is
  inactive at a later stage, $D \cup \Sigma \models Q$ if and only if some assignment maps each
  atom of $Q$ to a row of some stage of the same relation, that is, $Q$ holds in the union of the
  stages.

An assignment maps variables to constants and labelled nulls and fixes constants. Each step of a
chase sequence applies an active trigger of a dependency of $\Sigma$, an assignment that maps
each body atom to a row of the stage of the same relation while no assignment agreeing with it on
the body variables maps each head atom to such a row, by adding the head atoms, with distinct
labelled nulls not occurring in the stage for the variables of the head that do not occur in the
body; every stage has finitely many rows in each relation, and rows in only finitely many
relations. An instance assigns to each relation name a possibly infinite set of rows; it contains
$D$ when every row of $D$ is one of its rows of the same relation; a dependency holds in it when
every assignment that maps each body atom to a row of the same relation agrees, on the body
variables, with an assignment that maps each head atom to a row of the same relation; and $Q$
holds in it when some assignment maps each atom of $Q$ to a row of the same relation.

Source: [A. Calì, G. Gottlob and M. Kifer, *Taming the Infinite Chase: Query Answering under
Expressive Relational Constraints* (Theorem 2.10 and Definition 2.8,
pp. 8–9)][cali2013tamingv2], which states it for databases of constants. -/
theorem entails_iff_chase (tgds : Set TGD) (D : ChaseDB) (Q : List Atom) :
    (∀ s : FinChaseData, (chase tgds ∅).1.successful D s →
      (Entails tgds D Q ↔ ∃ σ : Match, ∀ a ∈ Q, a.2.map (Term.subst σ) ∈ s.sets s.length a.1)) ∧
    (∀ s : InfChaseData, (chase tgds ∅).1.fair D s →
      (Entails tgds D Q ↔ ∃ σ : Match, ∀ a ∈ Q, ∃ i, a.2.map (Term.subst σ) ∈ s.sets i a.1)) := by
  constructor
  · intro s hs
    have hfin : (chase tgds ∅).1.finSeq D s := by
      have h := hs
      rw [(chase tgds ∅).2.2.2.2.2.2.2.2.2.2.1] at h
      exact h.1
    obtain ⟨hs0, hsteps⟩ := finSeq_steps hfin
    constructor
    · intro hE
      refine hE (fun r => (s.sets s.length r : Set (List Term))) (fun r row hrow => ?_)
        (models_of_successful hs)
      have hrow' : row ∈ s.sets 0 r := by rw [hs0]; exact hrow
      exact subset_of_steps hsteps (Nat.zero_le _) le_rfl r hrow'
    · rintro ⟨σ, hσ⟩ M hD hM
      obtain ⟨g, hg⟩ := exists_hom_of_steps hsteps hM
        (fun r row hrow => hD r row (by rw [← hs0]; exact hrow)) le_rfl
      exact holds_of_hom hσ hg
  · intro s hs
    have hinf : (chase tgds ∅).1.infSeq D s := by
      have h := hs
      rw [(chase tgds ∅).2.2.2.2.2.2.2.2.2.2.2.2] at h
      exact h.1
    obtain ⟨hs0, hsteps⟩ := infSeq_steps hinf
    have hmono : ∀ i j, i ≤ j → ∀ r, s.sets i r ⊆ s.sets j r := fun i j hij r =>
      subset_of_steps (n := j) (fun k _ => hsteps k) hij le_rfl r
    constructor
    · intro hE
      obtain ⟨σ, hσ⟩ := hE (fun r => ⋃ i, (s.sets i r : Set (List Term)))
        (fun r row hrow => Set.mem_iUnion.2 ⟨0, by rw [Finset.mem_coe, hs0]; exact hrow⟩)
        (models_of_fair hs)
      exact ⟨σ, fun a ha => Set.mem_iUnion.1 (hσ a ha)⟩
    · rintro ⟨σ, hσ⟩ M hD hM
      obtain ⟨k, hk⟩ := exists_stage Q (fun a i => a.2.map (Term.subst σ) ∈ s.sets i a.1)
        (fun a i j hij hi => hmono i j hij a.1 hi) hσ
      obtain ⟨g, hg⟩ := exists_hom_of_steps (n := k) (fun i _ => hsteps i) hM
        (fun r row hrow => hD r row (by rw [← hs0]; exact hrow)) le_rfl
      exact holds_of_hom hk hg

end Cslib.Databases.TgdEgdChase
