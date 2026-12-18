/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.TgdEgdChase
public import Mathlib.Data.Seq.Defs

/-!
# Restricted chase sequences and their termination

Restricted chase derivations and chase sequences for knowledge bases of existential rules, and
their existential and universal termination, for knowledge bases and for rule sets.

## Main definitions

* `frontier`, `IsRule`, `IsDatabase`, `IsKB`: the frontier of a rule, existential rules (non-empty
  head), databases (finite and without nulls) and knowledge bases.
* `Loaded`, `Obsolete`: loaded and obsolete triggers.
* `IsChaseDerivation`, `IsFair`, `IsChaseSequence`: restricted chase derivations, fairness and
  restricted chase sequences.
* `ExistentiallyTerminates`, `UniversallyTerminates`, `RuleSetExistentiallyTerminates`,
  `RuleSetUniversallyTerminates`: termination of knowledge bases and of rule sets.
* `ctKB`, `ctRuleSet`: the classes of universally terminating knowledge bases and rule sets.

## Main results

* `IsChaseDerivation.get?_succ_eq_none`: a derivation ends at a fact set for which every loaded
  trigger is obsolete.
* `IsChaseDerivation.isFair_iff_of_terminatedAt`: a finite derivation is fair exactly when every
  trigger loaded for its last fact set is obsolete for it.

## Implementation notes

Rules, fact sets, matches and the restricted chase step are those of
`Cslib.Databases.TgdEgdChase`, the chase there being taken with no equality-generating
dependency. A rule is a tuple-generating dependency: a body and a head, both lists of atoms
`(r, ts)` with a relation name `r : ℕ` and a list `ts` of terms; its universally quantified
variables are the variables of its body, and its existential variables those of its head that
do not occur in its body. Relation names have no fixed arity: an atom matches only rows of its
own length. A fact set assigns each relation name a finite set of rows of terms; in a fact set
the terms `Term.var n` are the labelled nulls. A trigger is a rule with a match `σ : ℕ → Term`
defined on every variable; whether it is loaded or obsolete depends only on the values of `σ` on
the body variables. Possibly infinite sequences are Mathlib's `Stream'.Seq`, and a sequence
terminates when it is finite (`Stream'.Seq.Terminates`).

## References

* [D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You Want
  More than Fairness* (Section 2, Definition 3)][carral2025restrictedv1]
-/

@[expose] public section

namespace Cslib.Databases.RestrictedChase

open Cslib.Databases.TgdEgdChase
open Cslib.Databases.ConjunctiveQueries.WithConstants (Term)

/-!
## Rules, databases and knowledge bases
-/

/-- **Frontier of a rule.** For a tuple-generating dependency $\rho$ with body $B$ and head $H$,
both lists of atoms, the frontier of $\rho$ is the list of the variables of $B$, in the order of
$B$ and with repetitions, that also occur in $H$.

Source: [D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You
Want More than Fairness* (Section 2)][carral2025restrictedv1]. -/
def frontier (T : TGD) : List ℕ :=
  (atomVars T.body).filter fun v => v ∈ atomVars T.head

/-- **Existential rule.** A tuple-generating dependency $\rho$ with body $B$ and head $H$, both
lists of atoms, is an existential rule when its head $H$ is non-empty. Its body may be empty.

Source: [D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You
Want More than Fairness* (Section 2)][carral2025restrictedv1]. -/
def IsRule (T : TGD) : Prop :=
  T.head ≠ []

/-- **Database.** A fact set $D$, which assigns each relation name a finite set of rows of
terms, is a database when only finitely many relation names carry a row and every term of every
row is a constant, so that $D$ contains no labelled null.

Source: [D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You
Want More than Fairness* (Section 2)][carral2025restrictedv1]. -/
def IsDatabase (D : ChaseDB) : Prop :=
  FiniteDB D ∧ ∀ r, ∀ row ∈ D r, ∀ t ∈ row, ∃ c, t = Term.const c

/-- **Knowledge base.** A finite set $R$ of tuple-generating dependencies and a fact set $D$ form
a knowledge base $\langle R, D \rangle$ when every member of $R$ is an existential rule (its
head is non-empty) and $D$ is a database: only finitely many relation names carry a row of $D$,
and every term of every row of $D$ is a constant.

Source: [D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You
Want More than Fairness* (Section 2)][carral2025restrictedv1]. -/
def IsKB (R : Finset TGD) (D : ChaseDB) : Prop :=
  (∀ T ∈ R, IsRule T) ∧ IsDatabase D

/-!
## Triggers
-/

/-- **Loaded trigger.** For a tuple-generating dependency $\rho$ with body $B$, a match $\sigma$
sending every variable to a term, and a fact set $F$, the trigger $\langle \rho, \sigma \rangle$
is loaded for $F$ when $\sigma(B) \subseteq F$: for every atom $P(\vec t)$ of $B$, the row
$\sigma(\vec t)$ belongs to the relation $P$ of $F$, where $\sigma$ fixes constants.

Source: [D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You
Want More than Fairness* (Section 2)][carral2025restrictedv1]. -/
def Loaded (T : TGD) (σ : Match) (F : ChaseDB) : Prop :=
  ∀ a ∈ T.body, a.2.map (Term.subst σ) ∈ F a.1

/-- **Obsolete trigger.** For a tuple-generating dependency $\rho$ with body $B$ and head $H$, a
match $\sigma$ sending every variable to a term, and a fact set $F$, the trigger
$\langle \rho, \sigma \rangle$ is obsolete for $F$ when some match $\sigma'$ that agrees with
$\sigma$ on the variables of $B$ satisfies $\sigma'(H) \subseteq F$: for every atom $P(\vec t)$
of $H$, the row $\sigma'(\vec t)$ belongs to the relation $P$ of $F$, where $\sigma'$ fixes
constants.

Source: [D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You
Want More than Fairness* (Section 2)][carral2025restrictedv1]. -/
def Obsolete (T : TGD) (σ : Match) (F : ChaseDB) : Prop :=
  ∃ τ : Match, AgreesOn σ τ T.univVars ∧ ∀ b ∈ T.head, b.2.map (Term.subst τ) ∈ F b.1

/-!
## Chase derivations and chase sequences
-/

/-- **Restricted chase derivation.** For a set $R$ of tuple-generating dependencies and a fact
set $D$, a finite or infinite sequence $F_0, F_1, \dots$ of fact sets is a restricted chase
derivation for $\langle R, D \rangle$ when $F_0 = D$ and, for every index $i$ such that
$F_{i+1}$ is defined, $F_{i+1}$ is obtained from $F_i$ by one restricted chase step: there are a
rule $\rho \in R$ with body $B$ and head $H$ and a match $\sigma$ such that the trigger
$\langle \rho, \sigma \rangle$ is loaded and not obsolete for $F_i$, only finitely many relation
names carry a row of $F_i$ or of $F_{i+1}$, and $F_{i+1} = F_i \cup \sigma'(H)$ for a match
$\sigma'$ that agrees with $\sigma$ on the variables of $B$ and sends the variables of $H$ that do
not occur in $B$ to pairwise distinct labelled nulls occurring in no row of $F_i$.

Source: [D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You
Want More than Fairness* (Section 2, Definition 3)][carral2025restrictedv1]. -/
def IsChaseDerivation (R : Set TGD) (D : ChaseDB) (s : Stream'.Seq ChaseDB) : Prop :=
  s.get? 0 = some D ∧
    ∀ i F F', s.get? i = some F → s.get? (i + 1) = some F' →
      ∃ T σ, (chase R ∅).1.tgdStep T σ F F'

/-- **Fairness.** For a set $R$ of tuple-generating dependencies, a finite or infinite sequence
$F_0, F_1, \dots$ of fact sets is fair when, for every rule $\rho \in R$, every match $\sigma$
and every index $i$ such that the trigger $\langle \rho, \sigma \rangle$ is loaded for $F_i$,
there is an index $j \ge i$ of the sequence such that $\langle \rho, \sigma \rangle$ is obsolete
for $F_j$.

Source: [D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You
Want More than Fairness* (Section 2, Definition 3)][carral2025restrictedv1]. -/
def IsFair (R : Set TGD) (s : Stream'.Seq ChaseDB) : Prop :=
  ∀ T ∈ R, ∀ σ i F, s.get? i = some F → Loaded T σ F →
    ∃ j, i ≤ j ∧ ∃ F', s.get? j = some F' ∧ Obsolete T σ F'

/-- **Restricted chase sequence.** For a set $R$ of tuple-generating dependencies and a fact set
$D$, a restricted chase sequence for $\langle R, D \rangle$ is a fair restricted chase
derivation: a finite or infinite sequence $F_0, F_1, \dots$ with $F_0 = D$ in which every
defined $F_{i+1}$ arises from $F_i$ by one restricted chase step with a rule of $R$, and in which
every trigger $\langle \rho, \sigma \rangle$ with $\rho \in R$ that is loaded for some $F_i$ is
obsolete for some $F_j$ with $j \ge i$.

Source: [D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You
Want More than Fairness* (Section 2, Definition 3)][carral2025restrictedv1]. -/
def IsChaseSequence (R : Set TGD) (D : ChaseDB) (s : Stream'.Seq ChaseDB) : Prop :=
  IsChaseDerivation R D s ∧ IsFair R s

/-!
## Termination
-/

/-- **Existential termination of a knowledge base.** For a set $R$ of tuple-generating
dependencies and a fact set $D$, the pair $\langle R, D \rangle$ existentially terminates when
some restricted chase sequence for $\langle R, D \rangle$ terminates, that is, is finite.

Source: [D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You
Want More than Fairness* (Section 2)][carral2025restrictedv1]. -/
def ExistentiallyTerminates (R : Set TGD) (D : ChaseDB) : Prop :=
  ∃ s, IsChaseSequence R D s ∧ s.Terminates

/-- **Universal termination of a knowledge base.** For a set $R$ of tuple-generating
dependencies and a fact set $D$, the pair $\langle R, D \rangle$ universally terminates when every
restricted chase sequence for $\langle R, D \rangle$ terminates, that is, is finite.

Source: [D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You
Want More than Fairness* (Section 2)][carral2025restrictedv1]. -/
def UniversallyTerminates (R : Set TGD) (D : ChaseDB) : Prop :=
  ∀ s, IsChaseSequence R D s → s.Terminates

/-- **Existential termination of a rule set.** A set $R$ of tuple-generating dependencies
existentially terminates when, for every database $D$ (only finitely many relation names carry a
row of $D$, and every term of every row of $D$ is a constant), some restricted chase sequence for
$\langle R, D \rangle$ is finite.

Source: [D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You
Want More than Fairness* (Section 2)][carral2025restrictedv1]. -/
def RuleSetExistentiallyTerminates (R : Set TGD) : Prop :=
  ∀ D, IsDatabase D → ExistentiallyTerminates R D

/-- **Universal termination of a rule set.** A set $R$ of tuple-generating dependencies
universally terminates when, for every database $D$ (only finitely many relation names carry a
row of $D$, and every term of every row of $D$ is a constant), every restricted chase sequence
for $\langle R, D \rangle$ is finite.

Source: [D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You
Want More than Fairness* (Section 2)][carral2025restrictedv1]. -/
def RuleSetUniversallyTerminates (R : Set TGD) : Prop :=
  ∀ D, IsDatabase D → UniversallyTerminates R D

/-- **The class of universally terminating knowledge bases.** The class
$\mathsf{CT}^{\mathrm{rest}}_{\mathrm{KB}\,\forall}$ consists of the pairs $\langle R, D \rangle$
of a finite set $R$ of existential rules (tuple-generating dependencies with non-empty heads) and
a database $D$ (only finitely many relation names carry a row of $D$, and every term of every
row of $D$ is a constant) such that every restricted chase sequence for $\langle R, D \rangle$ is
finite.

Source: [D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You
Want More than Fairness* (Section 2)][carral2025restrictedv1]. -/
def ctKB : Set (Finset TGD × ChaseDB) :=
  {K | IsKB K.1 K.2 ∧ UniversallyTerminates K.1 K.2}

/-- **The class of universally terminating rule sets.** The class
$\mathsf{CT}^{\mathrm{rest}}_{R\,\forall}$ consists of the finite sets $R$ of existential rules
(tuple-generating dependencies with non-empty heads) such that, for every database $D$ (only
finitely many relation names carry a row of $D$, and every term of every row of $D$ is a
constant), every restricted chase sequence for $\langle R, D \rangle$ is finite.

Source: [D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You
Want More than Fairness* (Section 2)][carral2025restrictedv1]. -/
def ctRuleSet : Set (Finset TGD) :=
  {R | (∀ T ∈ R, IsRule T) ∧ RuleSetUniversallyTerminates R}

/-!
## Basic properties of derivations
-/

-- A restricted chase step for `R` is a loaded, non-obsolete trigger of a rule of `R`.
theorem tgdActive_iff {R : Set TGD} {T : TGD} {σ : Match} {F : ChaseDB} :
    (chase R ∅).1.tgdActive T σ F ↔ T ∈ R ∧ Loaded T σ F ∧ ¬ Obsolete T σ F := by
  rw [(chase R ∅).2.2.1, (chase R ∅).2.1]
  exact and_assoc

-- A restricted chase step adds facts and removes none.
theorem tgdStep_subset {R : Set TGD} {T : TGD} {σ : Match} {F F' : ChaseDB}
    (h : (chase R ∅).1.tgdStep T σ F F') (r : ℕ) : F r ⊆ F' r := by
  rw [(chase R ∅).2.2.2.1] at h
  obtain ⟨-, -, -, -, -, τ, -, -, -, rfl⟩ := h
  exact Finset.subset_union_left

-- The fact sets of a restricted chase derivation grow along the sequence.
theorem IsChaseDerivation.subset {R : Set TGD} {D : ChaseDB} {s : Stream'.Seq ChaseDB}
    (h : IsChaseDerivation R D s) {i j : ℕ} (hij : i ≤ j) {F F' : ChaseDB}
    (hi : s.get? i = some F) (hj : s.get? j = some F') (r : ℕ) : F r ⊆ F' r := by
  induction hij generalizing F' with
  | refl =>
    rw [hi] at hj
    cases hj
    exact Finset.Subset.refl _
  | @step k _ ih =>
    obtain ⟨G, hG⟩ := s.ge_stable (Nat.le_succ k) hj
    obtain ⟨T, σ, hstep⟩ := h.2 k G F' hG hj
    exact (ih hG).trans (tgdStep_subset hstep r)

/-- **A derivation ends where no trigger applies.** For a set $R$ of tuple-generating
dependencies, a fact set $D$ and a restricted chase derivation $F_0, F_1, \dots$ for
$\langle R, D \rangle$, if every trigger $\langle \rho, \sigma \rangle$ with $\rho \in R$ that is
loaded for $F_i$ is also obsolete for $F_i$, then the sequence ends at $F_i$: $F_{i+1}$ is not
defined.

Source: [D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You
Want More than Fairness* (Section 2)][carral2025restrictedv1]. -/
theorem IsChaseDerivation.get?_succ_eq_none {R : Set TGD} {D : ChaseDB}
    {s : Stream'.Seq ChaseDB} (h : IsChaseDerivation R D s) {i : ℕ} {F : ChaseDB}
    (hi : s.get? i = some F) (hF : ∀ T ∈ R, ∀ σ, Loaded T σ F → Obsolete T σ F) :
    s.get? (i + 1) = none := by
  cases hs : s.get? (i + 1) with
  | none => rfl
  | some F' =>
    obtain ⟨T, σ, hstep⟩ := h.2 i F F' hi hs
    rw [(chase R ∅).2.2.2.1] at hstep
    obtain ⟨hT, -, -, -, hact, -⟩ := hstep
    obtain ⟨-, hload, hobs⟩ := tgdActive_iff.1 hact
    exact absurd (hF T hT σ hload) hobs

/-- **Fairness of a finite derivation.** For a set $R$ of tuple-generating dependencies, a fact
set $D$ and a restricted chase derivation for $\langle R, D \rangle$ that ends at $F_n$ (it is
defined at the index $n$ and not at $n + 1$), the derivation is fair exactly when every trigger
$\langle \rho, \sigma \rangle$ with $\rho \in R$ that is loaded for $F_n$ is obsolete for $F_n$.
So a finite restricted chase sequence ends at a fact set for which no trigger is loaded and not
obsolete.

Source: derived here. -/
theorem IsChaseDerivation.isFair_iff_of_terminatedAt {R : Set TGD} {D : ChaseDB}
    {s : Stream'.Seq ChaseDB} (h : IsChaseDerivation R D s) {n : ℕ} {F : ChaseDB}
    (hn : s.get? n = some F) (hn' : s.get? (n + 1) = none) :
    IsFair R s ↔ ∀ T ∈ R, ∀ σ, Loaded T σ F → Obsolete T σ F := by
  have hle : ∀ {k G}, s.get? k = some G → k ≤ n := fun {k G} hk => by
    by_contra hkn
    rw [s.le_stable (show n + 1 ≤ k by omega) hn'] at hk
    cases hk
  constructor
  · intro hfair T hT σ hload
    obtain ⟨j, hnj, F', hj, hobs⟩ := hfair T hT σ n F hn hload
    obtain rfl : j = n := le_antisymm (hle hj) hnj
    rw [hn] at hj
    cases hj
    exact hobs
  · intro hF T hT σ i G hi hload
    refine ⟨n, hle hi, F, hn, hF T hT σ fun a ha => ?_⟩
    exact h.subset (hle hi) hi hn a.1 (hload a ha)

/-!
## Results and universal models
-/

/-- **Result of a sequence.** For a finite or infinite sequence $F_0, F_1, \dots$ of fact sets,
its result is the union $\bigcup_i F_i$: a row belongs to the relation $P$ of the result when it
belongs to the relation $P$ of some $F_i$. The result may contain infinitely many rows.

Source: [D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You
Want More than Fairness* (Section 2)][carral2025restrictedv1]. -/
def result (s : Stream'.Seq ChaseDB) (r : ℕ) : Set (List Term) :=
  {row | ∃ i F, s.get? i = some F ∧ row ∈ F r}

/-- **Model of a knowledge base.** For a set $R$ of tuple-generating dependencies and a fact set
$D$, a possibly infinite fact set $M$, which assigns each relation name a set of rows of terms,
is a model of $\langle R, D \rangle$ when every row of each relation of $D$ belongs to the same
relation of $M$, and every rule $\rho \in R$ with body $B$ and head $H$ holds in $M$: for every
match $\sigma$ sending every variable to a term with $\sigma(B) \subseteq M$, some match
$\sigma'$ that agrees with $\sigma$ on the variables of $B$ satisfies $\sigma'(H) \subseteq M$;
matches fix constants.

Source: derived here. -/
def IsModel (R : Set TGD) (D : ChaseDB) (M : ℕ → Set (List Term)) : Prop :=
  (∀ r, ∀ row ∈ D r, row ∈ M r) ∧
    ∀ T ∈ R, ∀ σ : Match, (∀ a ∈ T.body, a.2.map (Term.subst σ) ∈ M a.1) →
      ∃ τ : Match, AgreesOn σ τ T.univVars ∧ ∀ b ∈ T.head, b.2.map (Term.subst τ) ∈ M b.1

/-- **Universal model.** For a set $R$ of tuple-generating dependencies and a fact set $D$, a
possibly infinite fact set $U$ is a universal model of $\langle R, D \rangle$ when it is a model
of $\langle R, D \rangle$ (it contains $D$ and every rule of $R$ holds in it) and, for every model
$M$ of $\langle R, D \rangle$, some map $h$ from terms to terms that fixes every constant sends
every row of each relation of $U$ to a row of the same relation of $M$.

Source: [D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You
Want More than Fairness* (Section 1)][carral2025restrictedv1]. -/
def IsUniversalModel (R : Set TGD) (D : ChaseDB) (U : ℕ → Set (List Term)) : Prop :=
  IsModel R D U ∧
    ∀ M, IsModel R D M → ∃ h : Term → Term, (∀ c, h (Term.const c) = Term.const c) ∧
      ∀ r, ∀ row ∈ U r, row.map h ∈ M r

-- Finitely many rows of the result of a derivation lie together in one of its fact sets.
theorem IsChaseDerivation.exists_get?_forall_mem {R : Set TGD} {D : ChaseDB}
    {s : Stream'.Seq ChaseDB} (h : IsChaseDerivation R D s) (L : List (ℕ × List Term))
    (hL : ∀ f ∈ L, f.2 ∈ result s f.1) :
    ∃ i F, s.get? i = some F ∧ ∀ f ∈ L, f.2 ∈ F f.1 := by
  induction L with
  | nil => exact ⟨0, D, h.1, by simp⟩
  | cons f L ih =>
    obtain ⟨i, F, hi, hF⟩ := ih fun g hg => hL g (List.mem_cons_of_mem f hg)
    obtain ⟨j, G, hj, hG⟩ := hL f List.mem_cons_self
    rcases le_total i j with hij | hji
    · refine ⟨j, G, hj, ?_⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨hG, fun g hg => h.subset hij hi hj g.1 (hF g hg)⟩
    · refine ⟨i, F, hi, ?_⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨h.subset hji hj hi f.1 hG, hF⟩

-- A variable of the body of a loaded trigger is sent to a term occurring in the fact set.
theorem occurs_of_mem_univVars {T : TGD} {σ : Match} {F : ChaseDB} (hload : Loaded T σ F)
    {v : ℕ} (hv : v ∈ T.univVars) : occurs (σ v) F := by
  simp only [TGD.univVars, atomVars, List.mem_flatMap] at hv
  obtain ⟨a, ha, t, ht, hvt⟩ := hv
  cases t with
  | var w =>
    simp only [Cslib.Databases.ConjunctiveQueries.WithConstants.Term.vars,
      List.mem_singleton] at hvt
    subst hvt
    exact ⟨a.1, _, hload a ha, List.mem_map.2 ⟨_, ht, rfl⟩⟩
  | const c =>
    simp [Cslib.Databases.ConjunctiveQueries.WithConstants.Term.vars] at hvt

-- A variable of the head that is not existential is a variable of the body.
theorem mem_univVars_of_mem_head {T : TGD} {v : ℕ} (hv : v ∈ atomVars T.head)
    (hex : v ∉ T.exVars) : v ∈ T.univVars := by
  by_contra hb
  exact hex (List.mem_filter.2 ⟨hv, by simpa [TGD.univVars] using hb⟩)

-- One restricted chase step extends a constant-fixing map into a model of the rules.
theorem exists_hom_of_tgdStep {R : Set TGD} {D : ChaseDB} {M : ℕ → Set (List Term)}
    (hM : IsModel R D M) {T : TGD} {σ : Match} {F F' : ChaseDB}
    (hstep : (chase R ∅).1.tgdStep T σ F F') {g : Term → Term}
    (hc : ∀ c, g (Term.const c) = Term.const c) (hF : ∀ r, ∀ row ∈ F r, row.map g ∈ M r) :
    ∃ g' : Term → Term, (∀ c, g' (Term.const c) = Term.const c) ∧
      (∀ r, ∀ row ∈ F' r, row.map g' ∈ M r) ∧ ∀ t, occurs t F → g' t = g t := by
  classical
  rw [(chase R ∅).2.2.2.1] at hstep
  obtain ⟨hT, -, -, htrig, -, τ, hagree, hfresh, hdist, rfl⟩ := hstep
  rw [(chase R ∅).2.1] at htrig
  obtain ⟨-, hload⟩ := htrig
  have hsubst : ∀ t : Term, Term.subst (fun v => g (σ v)) t = g (Term.subst σ t) := by
    intro t
    cases t with
    | var v => rfl
    | const c => exact (hc c).symm
  obtain ⟨τ', hagree', hhead⟩ := hM.2 T hT (fun v => g (σ v)) fun a ha => by
    have hmem := hF a.1 _ (hload a ha)
    rwa [List.map_map, show g ∘ Term.subst σ = Term.subst (fun v => g (σ v)) from
      funext fun t => (hsubst t).symm] at hmem
  let g' : Term → Term := fun t =>
    match T.exVars.find? (fun y => decide (τ y = t)) with
    | some y => τ' y
    | none => g t
  have hnone : ∀ t, (∀ y ∈ T.exVars, τ y ≠ t) → g' t = g t := by
    intro t ht
    have : T.exVars.find? (fun y => decide (τ y = t)) = none :=
      List.find?_eq_none.2 fun y hy => by simpa using ht y hy
    simp only [g', this]
  have hex : ∀ y ∈ T.exVars, g' (τ y) = τ' y := by
    intro y hy
    cases hfind : T.exVars.find? (fun y' => decide (τ y' = τ y)) with
    | none =>
      exact absurd (List.find?_eq_none.1 hfind y hy) (by simp)
    | some y' =>
      have hy' := List.mem_of_find?_eq_some hfind
      have heq : τ y' = τ y := by simpa using List.find?_some hfind
      obtain rfl : y' = y := by
        by_contra hne
        exact hdist y' hy' y hy hne heq
      simp only [g', hfind]
  have hold : ∀ t, occurs t F → g' t = g t := by
    intro t ht
    refine hnone t fun y hy hyt => ?_
    obtain ⟨n, hn, hnF⟩ := hfresh y hy
    rw [← hyt, hn] at ht
    exact hnF ht
  refine ⟨g', fun c => ?_, fun r row hrow => ?_, hold⟩
  · rw [hnone _ fun y hy hyc => ?_, hc]
    obtain ⟨n, hn, -⟩ := hfresh y hy
    rw [hn] at hyc
    cases hyc
  · simp only [addFacts, Finset.mem_union, List.mem_toFinset, List.mem_map,
      List.mem_filter] at hrow
    rcases hrow with hrow | ⟨f, ⟨⟨b, hb, rfl⟩, hbr⟩, rfl⟩
    · rw [List.map_congr_left fun t ht => hold t ⟨r, row, hrow, ht⟩]
      exact hF r row hrow
    · have hr : b.1 = r := by simpa using hbr
      subst hr
      convert hhead b hb using 1
      rw [List.map_map]
      refine List.map_congr_left fun t ht => ?_
      cases t with
      | const c =>
        change g' (Term.const c) = Term.const c
        rw [hnone _ fun y hy hyc => ?_, hc]
        obtain ⟨n, hn, -⟩ := hfresh y hy
        rw [hn] at hyc
        cases hyc
      | var v =>
        have hvh : v ∈ atomVars T.head := by
          simp only [atomVars, List.mem_flatMap]
          exact ⟨b, hb, Term.var v, ht, by
            simp [Cslib.Databases.ConjunctiveQueries.WithConstants.Term.vars]⟩
        change g' (τ v) = τ' v
        by_cases hvex : v ∈ T.exVars
        · exact hex v hvex
        · have hvu := mem_univVars_of_mem_head hvh hvex
          rw [← hagree v hvu, hold _ (occurs_of_mem_univVars hload hvu)]
          exact hagree' v hvu

/-- **The result of a chase sequence is a universal model.** For a set $R$ of tuple-generating
dependencies, a fact set $D$ and a restricted chase sequence $F_0, F_1, \dots$ for
$\langle R, D \rangle$, the result $\bigcup_i F_i$ is a model of $\langle R, D \rangle$: it
contains $D$, and every rule of $R$ holds in it. Moreover, for every model $M$ of
$\langle R, D \rangle$, some map $h$ from terms to terms that fixes every constant sends every row
of each relation of the result to a row of the same relation of $M$.

Source: [D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You
Want More than Fairness* (Section 2)][carral2025restrictedv1]. -/
theorem IsChaseSequence.isUniversalModel_result {R : Set TGD} {D : ChaseDB}
    {s : Stream'.Seq ChaseDB} (hs : IsChaseSequence R D s) :
    IsUniversalModel R D (result s) := by
  classical
  obtain ⟨h, hfair⟩ := hs
  refine ⟨⟨fun r row hrow => ⟨0, D, h.1, hrow⟩, fun T hT σ hbody => ?_⟩, fun M hM => ?_⟩
  · -- a trigger loaded in the result is loaded in one fact set, and fairness makes it obsolete
    obtain ⟨i, F, hi, hF⟩ := h.exists_get?_forall_mem
      (T.body.map fun a => (a.1, a.2.map (Term.subst σ))) fun f hf => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hf
        exact hbody a ha
    have hload : Loaded T σ F := fun a ha => hF _ (List.mem_map_of_mem ha)
    obtain ⟨j, -, F', hj, τ, hagree, hhead⟩ := hfair T hT σ i F hi hload
    exact ⟨τ, hagree, fun b hb => ⟨j, F', hj, hhead b hb⟩⟩
  · -- build the maps along the sequence, each extending the previous one
    let Good : ℕ → (Term → Term) → Prop := fun k g =>
      (∀ c, g (Term.const c) = Term.const c) ∧
        ∀ F, s.get? k = some F → ∀ r, ∀ row ∈ F r, row.map g ∈ M r
    have hnext : ∀ k g, Good k g → ∃ g', Good (k + 1) g' ∧
        ∀ F, s.get? k = some F → ∀ t, occurs t F → g' t = g t := by
      intro k g hg
      cases hk : s.get? (k + 1) with
      | none =>
        refine ⟨g, ⟨hg.1, fun F hF => ?_⟩, fun _ _ _ _ => rfl⟩
        rw [hk] at hF
        cases hF
      | some F' =>
        obtain ⟨F, hF⟩ := s.ge_stable (Nat.le_succ k) hk
        obtain ⟨T, σ, hstep⟩ := h.2 k F F' hF hk
        obtain ⟨g', hc', hF', hagree⟩ := exists_hom_of_tgdStep hM hstep hg.1 (hg.2 F hF)
        refine ⟨g', ⟨hc', fun G hG => ?_⟩, fun G hG => ?_⟩
        · rw [hk] at hG
          cases hG
          exact hF'
        · rw [hF] at hG
          cases hG
          exact hagree
    let G : (k : ℕ) → {g : Term → Term // Good k g} := fun k =>
      Nat.rec ⟨id, fun c => rfl, fun F hF r row hrow => by
          rw [h.1] at hF
          cases hF
          simpa using hM.1 r row hrow⟩
        (fun k p => ⟨Classical.choose (hnext k p.1 p.2),
          (Classical.choose_spec (hnext k p.1 p.2)).1⟩) k
    have hstep : ∀ k F, s.get? k = some F → ∀ t, occurs t F → (G (k + 1)).1 t = (G k).1 t :=
      fun k F hF t ht => (Classical.choose_spec (hnext k (G k).1 (G k).2)).2 F hF t ht
    -- the maps are stable on a term from any fact set where it occurs
    have hstable : ∀ m Fm, s.get? m = some Fm → ∀ t, occurs t Fm → ∀ j, m ≤ j →
        (∃ Fj, s.get? j = some Fj) → (G j).1 t = (G m).1 t := by
      intro m Fm hm t ht j hmj
      induction j, hmj using Nat.le_induction with
      | base => exact fun _ => rfl
      | succ j hmj ih =>
        intro ⟨Fj', hj'⟩
        obtain ⟨Fj, hj⟩ := s.ge_stable (Nat.le_succ j) hj'
        obtain ⟨r, row, hrow, htrow⟩ := ht
        rw [hstep j Fj hj t ⟨r, row, h.subset hmj hm hj r hrow, htrow⟩, ih ⟨Fj, hj⟩]
    let idx : Term → ℕ := fun t =>
      if ht : ∃ k F, s.get? k = some F ∧ occurs t F then Classical.choose ht else 0
    refine ⟨fun t => (G (idx t)).1 t, fun c => (G _).2.1 c, fun r row hrow => ?_⟩
    obtain ⟨k, F, hk, hrowF⟩ := hrow
    have hagree : row.map (fun t => (G (idx t)).1 t) = row.map (G k).1 := by
      refine List.map_congr_left fun t ht => ?_
      have hocc : occurs t F := ⟨r, row, hrowF, ht⟩
      have hex : ∃ k F, s.get? k = some F ∧ occurs t F := ⟨k, F, hk, hocc⟩
      obtain ⟨Fi, hi, hoi⟩ := Classical.choose_spec hex
      have hidx : idx t = Classical.choose hex := dite_eq_left hex
      rw [hidx]
      rcases le_total (Classical.choose hex) k with hle | hle
      · exact (hstable _ Fi hi t hoi k hle ⟨F, hk⟩).symm
      · exact hstable k F hk t hocc _ hle ⟨Fi, hi⟩
    rw [hagree]
    exact (G k).2.2 F hk r row hrowF

end Cslib.Databases.RestrictedChase
