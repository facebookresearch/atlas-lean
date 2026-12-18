/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Relation
public import Mathlib.Order.Interval.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Data-free nfer

Nfer is a rule language for runtime verification that builds named intervals from timestamped
events. This file defines the syntax and semantics of its data-free fragment and its
satisfiability problem, following Kauffman, Larsen and Zimmermann.

Identifiers are natural numbers: the finite alphabets of event and interval identifiers of an
instance can be taken to consist of the identifiers it mentions. An interval is a closed nonempty
interval of natural numbers (Mathlib's `NonemptyInterval ℕ`, whose fields `fst` and `snd` are its
start and end) labeled by an identifier. A specification is a list of rules, and the vertices of
its dependency graph are the positions of that list. An evaluation order lists the strongly
connected components of the dependency graph in topological order; the source evaluates along a
topological sort that it does not fix.

## Main definitions

* `Cslib.Nfer.Rule`, `Cslib.Nfer.Rule.apply`: inclusive and exclusive rules and their semantics.
* `Cslib.Nfer.Specification.WellFormed`: no exclusive rule lies on a cycle of the dependency
  graph.
* `Cslib.Nfer.Specification.IsEvaluationOrder`, `Cslib.Nfer.Specification.evaluate`: evaluation
  orders and evaluation along them.
* `Cslib.Nfer.Specification.Satisfiable`: the satisfiability problem.
* The `Primcodable` instances on clock predicates and rules, so that specifications can be inputs
  of computable functions.

## Main results

* `Cslib.Nfer.Specification.exists_isEvaluationOrder`: every specification has an evaluation
  order.
* `Cslib.Nfer.Specification.evaluate_eq_of_wellFormed`: for a well-formed specification, the
  evaluation does not depend on the evaluation order.
* `Cslib.Nfer.Specification.satisfiable_iff_of_isEvaluationOrder`: satisfiability of a
  well-formed specification can be checked along any single evaluation order.

## References

* Sean Kauffman, Kim Guldstrand Larsen and Martin Zimmermann, *The Complexity of Data-Free Nfer*,
  arXiv:2407.03155v4 (2026), the version read: Section 2 and Tables 1 and 2 (syntax and
  semantics), the opening of Section 3 (the satisfiability problem) and Theorem 1 in Section 3.1
  (undecidability). It revises and extends their paper in Runtime Verification (RV 2024), Lecture
  Notes in Computer Science 15191, Springer, 2024, pp. 174–191,
  https://doi.org/10.1007/978-3-031-74234-7_11.
-/

@[expose] public section

namespace Cslib.Nfer

/-! ### Intervals and clock predicates -/

/-- **Intervals.** An interval $i = (\eta, s, e)$ consists of an identifier $\eta \in \mathbb{N}$
and timestamps $s \le e$ in $\mathbb{N}$, that is, a closed nonempty interval $[s, e]$ of natural
numbers labeled by $\eta$. We write $\mathrm{id}(i) = \eta$, $\mathrm{start}(i) = s$ and
$\mathrm{end}(i) = e$.

Source: Sean Kauffman, Kim Guldstrand Larsen and Martin Zimmermann, *The Complexity of Data-Free
Nfer*, arXiv:2407.03155v4 (2026), Section 2, p. 3 (intervals, with their identifier, start and end).
That version revises and extends their paper in Runtime Verification (RV 2024), Lecture Notes in
Computer Science 15191, Springer, 2024, pp. 174–191. -/
structure Interval extends NonemptyInterval ℕ where
  /-- The identifier labeling the interval. -/
  id : ℕ

/-- **Pools.** A pool is a set of intervals.

Source: Sean Kauffman, Kim Guldstrand Larsen and Martin Zimmermann, *The Complexity of Data-Free
Nfer*, arXiv:2407.03155v4 (2026), Section 2, p. 3 (pools). That version revises and extends their
paper in Runtime Verification (RV 2024), Lecture Notes in Computer Science 15191, Springer, 2024,
pp. 174–191. -/
abbrev Pool : Type := Set Interval

/-- **Clock predicates of inclusive rules.** The eight clock predicates $\mathsf{before}$,
$\mathsf{meet}$, $\mathsf{during}$, $\mathsf{coincide}$, $\mathsf{start}$, $\mathsf{finish}$,
$\mathsf{overlap}$ and $\mathsf{slice}$.

Source: Sean Kauffman, Kim Guldstrand Larsen and Martin Zimmermann, *The Complexity of Data-Free
Nfer*, arXiv:2407.03155v4 (2026), Section 2.1, p. 3 (the clock predicates of inclusive rules). That
version revises and extends their paper in Runtime Verification (RV 2024), Lecture Notes in Computer
Science 15191, Springer, 2024, pp. 174–191. -/
inductive InclusivePredicate
  /-- The clock predicate $\mathsf{before}$. -/
  | before
  /-- The clock predicate $\mathsf{meet}$. -/
  | meet
  /-- The clock predicate $\mathsf{during}$. -/
  | during
  /-- The clock predicate $\mathsf{coincide}$. -/
  | coincide
  /-- The clock predicate $\mathsf{start}$. -/
  | start
  /-- The clock predicate $\mathsf{finish}$. -/
  | finish
  /-- The clock predicate $\mathsf{overlap}$. -/
  | overlap
  /-- The clock predicate $\mathsf{slice}$. -/
  | slice

namespace InclusivePredicate

/-- **Constraints of the inclusive clock predicates.** For intervals $i$, $i_1$ and $i_2$, the
constraint $\oplus(i, i_1, i_2)$ of an inclusive clock predicate $\oplus$ is:
* $\mathsf{before}$: $\mathrm{end}(i_1) < \mathrm{start}(i_2)$,
  $\mathrm{start}(i) = \mathrm{start}(i_1)$ and $\mathrm{end}(i) = \mathrm{end}(i_2)$;
* $\mathsf{meet}$: $\mathrm{end}(i_1) = \mathrm{start}(i_2)$,
  $\mathrm{start}(i) = \mathrm{start}(i_1)$ and $\mathrm{end}(i) = \mathrm{end}(i_2)$;
* $\mathsf{during}$: $\mathrm{start}(i_2) = \mathrm{start}(i) \le \mathrm{start}(i_1)$ and
  $\mathrm{end}(i_1) \le \mathrm{end}(i_2) = \mathrm{end}(i)$;
* $\mathsf{coincide}$: $\mathrm{start}(i_1) = \mathrm{start}(i_2) = \mathrm{start}(i)$ and
  $\mathrm{end}(i_1) = \mathrm{end}(i_2) = \mathrm{end}(i)$;
* $\mathsf{start}$: $\mathrm{start}(i_1) = \mathrm{start}(i_2) = \mathrm{start}(i)$ and
  $\mathrm{end}(i) = \max(\mathrm{end}(i_1), \mathrm{end}(i_2))$;
* $\mathsf{finish}$: $\mathrm{end}(i) = \mathrm{end}(i_1) = \mathrm{end}(i_2)$ and
  $\mathrm{start}(i) = \min(\mathrm{start}(i_1), \mathrm{start}(i_2))$;
* $\mathsf{overlap}$: $\mathrm{start}(i_1) < \mathrm{end}(i_2)$,
  $\mathrm{start}(i_2) < \mathrm{end}(i_1)$,
  $\mathrm{start}(i) = \min(\mathrm{start}(i_1), \mathrm{start}(i_2))$ and
  $\mathrm{end}(i) = \max(\mathrm{end}(i_1), \mathrm{end}(i_2))$;
* $\mathsf{slice}$: $\mathrm{start}(i_1) < \mathrm{end}(i_2)$,
  $\mathrm{start}(i_2) < \mathrm{end}(i_1)$,
  $\mathrm{start}(i) = \max(\mathrm{start}(i_1), \mathrm{start}(i_2))$ and
  $\mathrm{end}(i) = \min(\mathrm{end}(i_1), \mathrm{end}(i_2))$.

Source: Sean Kauffman, Kim Guldstrand Larsen and Martin Zimmermann, *The Complexity of Data-Free
Nfer*, arXiv:2407.03155v4 (2026), Table 1, p. 4. That version revises and extends their paper in
Runtime Verification (RV 2024), Lecture Notes in Computer Science 15191, Springer, 2024, pp.
174–191. -/
def Holds : InclusivePredicate → Interval → Interval → Interval → Prop
  | before, i, i₁, i₂ => i₁.snd < i₂.fst ∧ i.fst = i₁.fst ∧ i.snd = i₂.snd
  | meet, i, i₁, i₂ => i₁.snd = i₂.fst ∧ i.fst = i₁.fst ∧ i.snd = i₂.snd
  | during, i, i₁, i₂ => i₂.fst = i.fst ∧ i.fst ≤ i₁.fst ∧ i₁.snd ≤ i₂.snd ∧ i₂.snd = i.snd
  | coincide, i, i₁, i₂ =>
    i₁.fst = i₂.fst ∧ i₂.fst = i.fst ∧ i₁.snd = i₂.snd ∧ i₂.snd = i.snd
  | start, i, i₁, i₂ => i₁.fst = i₂.fst ∧ i₂.fst = i.fst ∧ i.snd = max i₁.snd i₂.snd
  | finish, i, i₁, i₂ => i.snd = i₁.snd ∧ i₁.snd = i₂.snd ∧ i.fst = min i₁.fst i₂.fst
  | overlap, i, i₁, i₂ => i₁.fst < i₂.snd ∧ i₂.fst < i₁.snd ∧
    i.fst = min i₁.fst i₂.fst ∧ i.snd = max i₁.snd i₂.snd
  | slice, i, i₁, i₂ => i₁.fst < i₂.snd ∧ i₂.fst < i₁.snd ∧
    i.fst = max i₁.fst i₂.fst ∧ i.snd = min i₁.snd i₂.snd

/-- **Inclusive clock predicates as numbers.** The bijection from the inclusive clock predicates
to $\{0, 1, \dots, 7\}$ sending $\mathsf{before}$, $\mathsf{meet}$, $\mathsf{during}$,
$\mathsf{coincide}$, $\mathsf{start}$, $\mathsf{finish}$, $\mathsf{overlap}$ and $\mathsf{slice}$
to $0, 1, \dots, 7$ in this order.

Source: derived here. -/
def equivFin : InclusivePredicate ≃ Fin 8 where
  toFun
    | before => 0
    | meet => 1
    | during => 2
    | coincide => 3
    | start => 4
    | finish => 5
    | overlap => 6
    | slice => 7
  invFun := ![before, meet, during, coincide, start, finish, overlap, slice]
  left_inv op := by cases op <;> rfl
  right_inv k := by fin_cases k <;> rfl

-- Inclusive clock predicates are encoded by their numbers.
instance instPrimcodable : Primcodable InclusivePredicate :=
  Primcodable.ofEquiv _ equivFin

end InclusivePredicate

/-- **Clock predicates of exclusive rules.** The three clock predicates $\mathsf{after}$,
$\mathsf{follow}$ and $\mathsf{contain}$.

Source: Sean Kauffman, Kim Guldstrand Larsen and Martin Zimmermann, *The Complexity of Data-Free
Nfer*, arXiv:2407.03155v4 (2026), Section 2.1, p. 3 (the clock predicates of exclusive rules). That
version revises and extends their paper in Runtime Verification (RV 2024), Lecture Notes in Computer
Science 15191, Springer, 2024, pp. 174–191. -/
inductive ExclusivePredicate
  /-- The clock predicate $\mathsf{after}$. -/
  | after
  /-- The clock predicate $\mathsf{follow}$. -/
  | follow
  /-- The clock predicate $\mathsf{contain}$. -/
  | contain

namespace ExclusivePredicate

/-- **Constraints of the exclusive clock predicates.** For intervals $i_1$ and $i_2$, the
constraint $\ominus(i_1, i_2)$ of an exclusive clock predicate $\ominus$ is:
* $\mathsf{after}$: $\mathrm{start}(i_1) > \mathrm{end}(i_2)$;
* $\mathsf{follow}$: $\mathrm{start}(i_1) = \mathrm{end}(i_2)$;
* $\mathsf{contain}$: $\mathrm{start}(i_2) \ge \mathrm{start}(i_1)$ and
  $\mathrm{end}(i_2) \le \mathrm{end}(i_1)$, that is, $i_2$ lies within $i_1$.

Source: Sean Kauffman, Kim Guldstrand Larsen and Martin Zimmermann, *The Complexity of Data-Free
Nfer*, arXiv:2407.03155v4 (2026), Table 2, p. 4. That version revises and extends their paper in
Runtime Verification (RV 2024), Lecture Notes in Computer Science 15191, Springer, 2024, pp.
174–191. -/
def Holds : ExclusivePredicate → Interval → Interval → Prop
  | after, i₁, i₂ => i₂.snd < i₁.fst
  | follow, i₁, i₂ => i₁.fst = i₂.snd
  | contain, i₁, i₂ => i₁.fst ≤ i₂.fst ∧ i₂.snd ≤ i₁.snd

/-- **Exclusive clock predicates as numbers.** The bijection from the exclusive clock predicates
to $\{0, 1, 2\}$ sending $\mathsf{after}$, $\mathsf{follow}$ and $\mathsf{contain}$ to $0, 1, 2$
in this order.

Source: derived here. -/
def equivFin : ExclusivePredicate ≃ Fin 3 where
  toFun
    | after => 0
    | follow => 1
    | contain => 2
  invFun := ![after, follow, contain]
  left_inv op := by cases op <;> rfl
  right_inv k := by fin_cases k <;> rfl

-- Exclusive clock predicates are encoded by their numbers.
instance instPrimcodable : Primcodable ExclusivePredicate :=
  Primcodable.ofEquiv _ equivFin

end ExclusivePredicate

/-! ### Rules and specifications -/

/-- **Rules.** A data-free nfer rule is either an inclusive rule
$\eta \leftarrow \eta_1 \oplus \eta_2$, with an inclusive clock predicate $\oplus$, or an exclusive
rule $\eta \leftarrow \eta_1 \;\mathsf{unless}\; \ominus\; \eta_2$, with an exclusive clock
predicate $\ominus$, where $\eta, \eta_1, \eta_2 \in \mathbb{N}$ are identifiers.

Source: Sean Kauffman, Kim Guldstrand Larsen and Martin Zimmermann, *The Complexity of Data-Free
Nfer*, arXiv:2407.03155v4 (2026), Section 2.1, p. 3 (inclusive and exclusive rules). That version
revises and extends their paper in Runtime Verification (RV 2024), Lecture Notes in Computer Science
15191, Springer, 2024, pp. 174–191. -/
inductive Rule
  /-- The inclusive rule $\eta \leftarrow \eta_1 \oplus \eta_2$. -/
  | inclusive (η η₁ : ℕ) (op : InclusivePredicate) (η₂ : ℕ)
  /-- The exclusive rule $\eta \leftarrow \eta_1 \;\mathsf{unless}\; \ominus\; \eta_2$. -/
  | exclusive (η η₁ : ℕ) (op : ExclusivePredicate) (η₂ : ℕ)

namespace Rule

/-- **Left-hand side of a rule.** The identifier $\eta$ on the left-hand side of the rule
$\eta \leftarrow \eta_1 \oplus \eta_2$ or $\eta \leftarrow \eta_1 \;\mathsf{unless}\; \ominus\;
\eta_2$.

Source: Sean Kauffman, Kim Guldstrand Larsen and Martin Zimmermann, *The Complexity of Data-Free
Nfer*, arXiv:2407.03155v4 (2026), Section 2.1, p. 3 (the left-hand side of a rule). That version
revises and extends their paper in Runtime Verification (RV 2024), Lecture Notes in Computer Science
15191, Springer, 2024, pp. 174–191. -/
def lhs : Rule → ℕ
  | inclusive η _ _ _ => η
  | exclusive η _ _ _ => η

/-- **Right-hand side of a rule.** The list $[\eta_1, \eta_2]$ of the identifiers on the
right-hand side of the rule $\eta \leftarrow \eta_1 \oplus \eta_2$ or
$\eta \leftarrow \eta_1 \;\mathsf{unless}\; \ominus\; \eta_2$.

Source: Sean Kauffman, Kim Guldstrand Larsen and Martin Zimmermann, *The Complexity of Data-Free
Nfer*, arXiv:2407.03155v4 (2026), Section 2.1, p. 3 (the right-hand side of a rule). That version
revises and extends their paper in Runtime Verification (RV 2024), Lecture Notes in Computer Science
15191, Springer, 2024, pp. 174–191. -/
def rhs : Rule → List ℕ
  | inclusive _ η₁ _ η₂ => [η₁, η₂]
  | exclusive _ η₁ _ η₂ => [η₁, η₂]

/-- **Exclusive rules.** A rule is exclusive when it has the form
$\eta \leftarrow \eta_1 \;\mathsf{unless}\; \ominus\; \eta_2$.

Source: Sean Kauffman, Kim Guldstrand Larsen and Martin Zimmermann, *The Complexity of Data-Free
Nfer*, arXiv:2407.03155v4 (2026), Section 2.1, p. 3 (exclusive rules). That version revises and
extends their paper in Runtime Verification (RV 2024), Lecture Notes in Computer Science 15191,
Springer, 2024, pp. 174–191. -/
def IsExclusive : Rule → Prop
  | inclusive _ _ _ _ => False
  | exclusive _ _ _ _ => True

/-- **Semantics of a rule.** For a pool $\pi$, the rule $\delta$ produces the pool
$R[\![\delta]\!]\pi$:
* the inclusive rule $\eta \leftarrow \eta_1 \oplus \eta_2$ produces the intervals $i$ with
  $\mathrm{id}(i) = \eta$ for which there are $i_1, i_2 \in \pi$, not necessarily distinct, with
  $\mathrm{id}(i_1) = \eta_1$, $\mathrm{id}(i_2) = \eta_2$ and $\oplus(i, i_1, i_2)$;
* the exclusive rule $\eta \leftarrow \eta_1 \;\mathsf{unless}\; \ominus\; \eta_2$ produces the
  intervals $i$ with $\mathrm{id}(i) = \eta$ for which there is $i_1 \in \pi$ with
  $\mathrm{id}(i_1) = \eta_1$, $\mathrm{start}(i) = \mathrm{start}(i_1)$ and
  $\mathrm{end}(i) = \mathrm{end}(i_1)$ such that no $i_2 \in \pi$ has $i_2 \ne i_1$,
  $\mathrm{id}(i_2) = \eta_2$ and $\ominus(i_1, i_2)$.

Source: Sean Kauffman, Kim Guldstrand Larsen and Martin Zimmermann, *The Complexity of Data-Free
Nfer*, arXiv:2407.03155v4 (2026), Section 2.2, the semantics $R$ of inclusive rules (p. 3) and of
exclusive rules (p. 4). That version revises and extends their paper in Runtime Verification (RV
2024), Lecture Notes in Computer Science 15191, Springer, 2024, pp. 174–191. -/
def apply : Rule → Pool → Pool
  | inclusive η η₁ op η₂, π =>
    {i | ∃ i₁ ∈ π, ∃ i₂ ∈ π, i.id = η ∧ i₁.id = η₁ ∧ i₂.id = η₂ ∧ op.Holds i i₁ i₂}
  | exclusive η η₁ op η₂, π =>
    {i | ∃ i₁ ∈ π, i.id = η ∧ i₁.id = η₁ ∧ i.fst = i₁.fst ∧ i.snd = i₁.snd ∧
      ¬∃ i₂ ∈ π, i₂ ≠ i₁ ∧ i₂.id = η₂ ∧ op.Holds i₁ i₂}

theorem id_of_mem_apply {δ : Rule} {π : Pool} {i : Interval} (hi : i ∈ δ.apply π) :
    i.id = δ.lhs := by
  cases δ with
  | inclusive η η₁ op η₂ =>
    obtain ⟨_, _, _, _, h, _⟩ := hi
    exact h
  | exclusive η η₁ op η₂ =>
    obtain ⟨_, _, h, _⟩ := hi
    exact h

theorem apply_congr {δ : Rule} {α β : Pool}
    (h : ∀ i : Interval, i.id ∈ δ.rhs → (i ∈ α ↔ i ∈ β)) : δ.apply α = δ.apply β := by
  cases δ with
  | inclusive η η₁ op η₂ =>
    have h₁ : ∀ i : Interval, i.id = η₁ → (i ∈ α ↔ i ∈ β) := fun i hi ↦ h i (by simp [rhs, hi])
    have h₂ : ∀ i : Interval, i.id = η₂ → (i ∈ α ↔ i ∈ β) := fun i hi ↦ h i (by simp [rhs, hi])
    ext i
    constructor
    · rintro ⟨i₁, hi₁, i₂, hi₂, h₀, e₁, e₂, hop⟩
      exact ⟨i₁, (h₁ i₁ e₁).1 hi₁, i₂, (h₂ i₂ e₂).1 hi₂, h₀, e₁, e₂, hop⟩
    · rintro ⟨i₁, hi₁, i₂, hi₂, h₀, e₁, e₂, hop⟩
      exact ⟨i₁, (h₁ i₁ e₁).2 hi₁, i₂, (h₂ i₂ e₂).2 hi₂, h₀, e₁, e₂, hop⟩
  | exclusive η η₁ op η₂ =>
    have h₁ : ∀ i : Interval, i.id = η₁ → (i ∈ α ↔ i ∈ β) := fun i hi ↦ h i (by simp [rhs, hi])
    have h₂ : ∀ i : Interval, i.id = η₂ → (i ∈ α ↔ i ∈ β) := fun i hi ↦ h i (by simp [rhs, hi])
    ext i
    constructor
    · rintro ⟨i₁, hi₁, h₀, e₁, hs, he, hno⟩
      refine ⟨i₁, (h₁ i₁ e₁).1 hi₁, h₀, e₁, hs, he, ?_⟩
      rintro ⟨i₂, hi₂, hne, e₂, hop⟩
      exact hno ⟨i₂, (h₂ i₂ e₂).2 hi₂, hne, e₂, hop⟩
    · rintro ⟨i₁, hi₁, h₀, e₁, hs, he, hno⟩
      refine ⟨i₁, (h₁ i₁ e₁).2 hi₁, h₀, e₁, hs, he, ?_⟩
      rintro ⟨i₂, hi₂, hne, e₂, hop⟩
      exact hno ⟨i₂, (h₂ i₂ e₂).1 hi₂, hne, e₂, hop⟩

theorem apply_mono {δ : Rule} (hδ : ¬δ.IsExclusive) {α β : Pool} (h : α ⊆ β) :
    δ.apply α ⊆ δ.apply β := by
  cases δ with
  | inclusive η η₁ op η₂ =>
    rintro i ⟨i₁, hi₁, i₂, hi₂, hrest⟩
    exact ⟨i₁, h hi₁, i₂, h hi₂, hrest⟩
  | exclusive η η₁ op η₂ => exact absurd trivial hδ

/-- **Rules as tuples.** The bijection sending the inclusive rule
$\eta \leftarrow \eta_1 \oplus \eta_2$ to $(\eta, \eta_1, \oplus, \eta_2)$ in the left summand and
the exclusive rule $\eta \leftarrow \eta_1 \;\mathsf{unless}\; \ominus\; \eta_2$ to
$(\eta, \eta_1, \ominus, \eta_2)$ in the right summand of
$(\mathbb{N} \times \mathbb{N} \times C_{\mathrm{inc}} \times \mathbb{N}) \sqcup
(\mathbb{N} \times \mathbb{N} \times C_{\mathrm{exc}} \times \mathbb{N})$, where
$C_{\mathrm{inc}}$ is the set of the eight inclusive clock predicates and $C_{\mathrm{exc}}$ the
set of the three exclusive ones.

Source: derived here. -/
def equivSum :
    Rule ≃ (ℕ × ℕ × InclusivePredicate × ℕ) ⊕ (ℕ × ℕ × ExclusivePredicate × ℕ) where
  toFun
    | inclusive η η₁ op η₂ => .inl (η, η₁, op, η₂)
    | exclusive η η₁ op η₂ => .inr (η, η₁, op, η₂)
  invFun
    | .inl (η, η₁, op, η₂) => inclusive η η₁ op η₂
    | .inr (η, η₁, op, η₂) => exclusive η η₁ op η₂
  left_inv δ := by cases δ <;> rfl
  right_inv s := by rcases s with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> rfl

-- Rules are encoded through their tuples, with identifiers as natural numbers and clock
-- predicates by their numbers.
instance instPrimcodable : Primcodable Rule :=
  Primcodable.ofEquiv _ equivSum

end Rule

/-- **Semantics of a list of rules.** For a list of rules and a pool $\pi$, the pool
$S[\![\delta_1 \cdots \delta_n]\!]\pi$ is defined by $S[\![\varepsilon]\!]\pi = \pi$ and
$S[\![\delta_1 \cdots \delta_n]\!]\pi = S[\![\delta_2 \cdots \delta_n]\!](\pi \cup
R[\![\delta_1]\!]\pi)$ for $n > 0$.

Source: Sean Kauffman, Kim Guldstrand Larsen and Martin Zimmermann, *The Complexity of Data-Free
Nfer*, arXiv:2407.03155v4 (2026), Section 2.2, p. 5 (the semantics $S$ of a list of rules). That
version revises and extends their paper in Runtime Verification (RV 2024), Lecture Notes in Computer
Science 15191, Springer, 2024, pp. 174–191. -/
def applyRules : List Rule → Pool → Pool
  | [], π => π
  | δ :: δs, π => applyRules δs (π ∪ δ.apply π)

/-- **Iteration to a fixed point.** For a list $B$ of rules and a pool $\pi$, the union
$\bigcup_{n \in \mathbb{N}} S[\![B]\!]^n \pi$ of the iterates of $S[\![B]\!]$ on $\pi$.

Source: Sean Kauffman, Kim Guldstrand Larsen and Martin Zimmermann, *The Complexity of Data-Free
Nfer*, arXiv:2407.03155v4 (2026), Section 2.2, p. 5 (each component is iterated until a fixed point
is reached, in the definition of the semantics $T$). That version revises and extends their paper in
Runtime Verification (RV 2024), Lecture Notes in Computer Science 15191, Springer, 2024, pp.
174–191. -/
def saturate (B : List Rule) (π : Pool) : Pool :=
  ⋃ n : ℕ, (applyRules B)^[n] π

theorem subset_applyRules (P : List Rule) (π : Pool) : π ⊆ applyRules P π := by
  induction P generalizing π with
  | nil => exact fun _ h ↦ h
  | cons δ P ih => exact Set.subset_union_left.trans (ih _)

theorem applyRules_subset (P : List Rule) (π : Pool) :
    applyRules P π ⊆ π ∪ {i | ∃ δ ∈ P, i.id = δ.lhs} := by
  induction P generalizing π with
  | nil => exact Set.subset_union_left
  | cons δ P ih =>
    intro i hi
    rcases ih _ hi with (h | h) | ⟨δ', hδ', e⟩
    · exact Or.inl h
    · exact Or.inr ⟨δ, List.mem_cons_self, Rule.id_of_mem_apply h⟩
    · exact Or.inr ⟨δ', List.mem_cons_of_mem _ hδ', e⟩

-- The rules of a list read only the intervals whose identifiers occur on their right-hand sides.
theorem applyRules_union_comm {P : List Rule} {α β : Pool}
    (h : ∀ i : Interval, (∃ δ ∈ P, i.id ∈ δ.rhs) → (i ∈ α ↔ i ∈ β)) :
    applyRules P α ∪ β = α ∪ applyRules P β := by
  induction P generalizing α β with
  | nil => rfl
  | cons δ P ih =>
    have hδ : δ.apply α = δ.apply β :=
      Rule.apply_congr fun i hi ↦ h i ⟨δ, List.mem_cons_self, hi⟩
    have key := ih (α := α ∪ δ.apply α) (β := β ∪ δ.apply β) fun i ⟨δ', hδ', hi⟩ ↦ by
      rw [hδ, Set.mem_union, Set.mem_union, h i ⟨δ', List.mem_cons_of_mem _ hδ', hi⟩]
    ext i
    have hk := Set.ext_iff.mp key i
    have s₁ : i ∈ δ.apply α → i ∈ applyRules P (α ∪ δ.apply α) :=
      fun hi ↦ subset_applyRules _ _ (Or.inr hi)
    have s₂ : i ∈ δ.apply β → i ∈ applyRules P (β ∪ δ.apply β) :=
      fun hi ↦ subset_applyRules _ _ (Or.inr hi)
    have hX : i ∈ δ.apply α ↔ i ∈ δ.apply β := by rw [hδ]
    simp only [applyRules, Set.mem_union] at hk ⊢
    tauto

theorem subset_iterate_applyRules (P : List Rule) (π : Pool) (n : ℕ) :
    π ⊆ (applyRules P)^[n] π := by
  induction n with
  | zero => exact fun _ h ↦ h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_applyRules _ _)

theorem iterate_applyRules_mono (P : List Rule) (π : Pool) {m n : ℕ} (h : m ≤ n) :
    (applyRules P)^[m] π ⊆ (applyRules P)^[n] π := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact subset_iterate_applyRules _ _ _

theorem subset_saturate (P : List Rule) (π : Pool) : π ⊆ saturate P π :=
  Set.subset_iUnion_of_subset 0 fun _ h ↦ h

theorem saturate_subset (P : List Rule) (π : Pool) :
    saturate P π ⊆ π ∪ {i | ∃ δ ∈ P, i.id = δ.lhs} := by
  refine Set.iUnion_subset fun n ↦ ?_
  induction n with
  | zero => exact Set.subset_union_left
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (applyRules_subset _ _).trans (Set.union_subset ih Set.subset_union_right)

-- Iterating the rules of a list reads only the intervals whose identifiers occur on their
-- right-hand sides.
theorem saturate_union_comm {P : List Rule} {α β : Pool}
    (h : ∀ i : Interval, (∃ δ ∈ P, i.id ∈ δ.rhs) → (i ∈ α ↔ i ∈ β)) :
    saturate P α ∪ β = α ∪ saturate P β := by
  have step : ∀ n, (∀ i : Interval, (∃ δ ∈ P, i.id ∈ δ.rhs) →
      (i ∈ (applyRules P)^[n] α ↔ i ∈ (applyRules P)^[n] β)) ∧
      (applyRules P)^[n] α ∪ β = α ∪ (applyRules P)^[n] β := by
    intro n
    induction n with
    | zero => exact ⟨h, rfl⟩
    | succ n ih =>
      obtain ⟨hr, he⟩ := ih
      have hαa := subset_iterate_applyRules P α n
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      generalize (applyRules P)^[n] α = a at hr he hαa ⊢
      generalize (applyRules P)^[n] β = b at hr he ⊢
      have hf := applyRules_union_comm hr
      have ha : a ⊆ applyRules P a := subset_applyRules _ _
      have hb : b ⊆ applyRules P b := subset_applyRules _ _
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · have hfi := Set.ext_iff.mp hf i
        have hri := hr i hi
        have hai := @ha i
        have hbi := @hb i
        simp only [Set.mem_union] at hfi
        tauto
      · ext i
        have hfi := Set.ext_iff.mp hf i
        have hei := Set.ext_iff.mp he i
        have hai := @ha i
        have hbi := @hb i
        have hαi := @hαa i
        simp only [Set.mem_union] at hfi hei ⊢
        tauto
  ext i
  simp only [saturate, Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro (⟨n, hn⟩ | hi)
    · have := Set.ext_iff.mp (step n).2 i
      simp only [Set.mem_union] at this
      rcases this.1 (Or.inl hn) with h₁ | h₁
      · exact Or.inl h₁
      · exact Or.inr ⟨n, h₁⟩
    · exact Or.inr ⟨0, hi⟩
  · rintro (hi | ⟨n, hn⟩)
    · exact Or.inl ⟨0, hi⟩
    · have := Set.ext_iff.mp (step n).2 i
      simp only [Set.mem_union] at this
      rcases this.2 (Or.inr hn) with h₁ | h₁
      · exact Or.inl ⟨n, h₁⟩
      · exact Or.inr h₁

/-- **Independent lists of rules commute.** Let $P$ and $Q$ be lists of rules such that no
identifier on the left-hand side of a rule of $P$ appears on the right-hand side of a rule of $Q$,
and no identifier on the left-hand side of a rule of $Q$ appears on the right-hand side of a rule
of $P$. For a list $B$ of rules and a pool $\rho$, write $\overline{B}(\rho)$ for the union
$\bigcup_{n \in \mathbb{N}} S[\![B]\!]^n \rho$ of the iterates of $S[\![B]\!]$ on $\rho$. Then
$\overline{P}(\overline{Q}(\pi)) = \overline{Q}(\overline{P}(\pi))$ for every pool $\pi$.

Source: derived here. -/
theorem saturate_saturate_comm {P Q : List Rule}
    (hPQ : ∀ δ ∈ P, ∀ δ' ∈ Q, δ.lhs ∉ δ'.rhs) (hQP : ∀ δ ∈ Q, ∀ δ' ∈ P, δ.lhs ∉ δ'.rhs)
    (π : Pool) : saturate P (saturate Q π) = saturate Q (saturate P π) := by
  have key : ∀ {P Q : List Rule}, (∀ δ ∈ Q, ∀ δ' ∈ P, δ.lhs ∉ δ'.rhs) →
      saturate P (saturate Q π) = saturate Q π ∪ saturate P π := by
    intro P Q hQP
    have hframe := saturate_union_comm (P := P) (α := saturate Q π) (β := π)
      fun i ⟨δ', hδ', hi⟩ ↦ by
        refine ⟨fun h ↦ ?_, fun h ↦ subset_saturate _ _ h⟩
        rcases saturate_subset Q π h with h | ⟨δ, hδ, e⟩
        · exact h
        · exact absurd (by rw [← e]; exact hi) (hQP δ hδ δ' hδ')
    rw [← hframe]
    exact (Set.union_eq_left.mpr ((subset_saturate Q π).trans (subset_saturate _ _))).symm
  rw [key hQP, key hPQ, Set.union_comm]

theorem apply_subset_applyRules {δ : Rule} (hδ : ¬δ.IsExclusive) {P : List Rule} (h : δ ∈ P)
    (π : Pool) : δ.apply π ⊆ applyRules P π := by
  induction P generalizing π with
  | nil => simp at h
  | cons δ' P ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Set.subset_union_right.trans (subset_applyRules _ _)
    · exact (Rule.apply_mono hδ Set.subset_union_left).trans (ih h _)

theorem applyRules_subset_of_closed {P : List Rule} (hP : ∀ δ ∈ P, ¬δ.IsExclusive) {X : Pool}
    (hX : ∀ δ ∈ P, δ.apply X ⊆ X) {π : Pool} (hπ : π ⊆ X) : applyRules P π ⊆ X := by
  induction P generalizing π with
  | nil => exact hπ
  | cons δ P ih =>
    refine ih (fun δ' h ↦ hP δ' (List.mem_cons_of_mem _ h))
      (fun δ' h ↦ hX δ' (List.mem_cons_of_mem _ h)) (Set.union_subset hπ ?_)
    exact (Rule.apply_mono (hP δ List.mem_cons_self) hπ).trans (hX δ List.mem_cons_self)

theorem saturate_subset_of_closed {P : List Rule} (hP : ∀ δ ∈ P, ¬δ.IsExclusive) {X : Pool}
    (hX : ∀ δ ∈ P, δ.apply X ⊆ X) {π : Pool} (hπ : π ⊆ X) : saturate P π ⊆ X := by
  refine Set.iUnion_subset fun n ↦ ?_
  induction n with
  | zero => exact hπ
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact applyRules_subset_of_closed hP hX ih

theorem apply_saturate_subset {P : List Rule} (hP : ∀ δ ∈ P, ¬δ.IsExclusive) {δ : Rule}
    (hδ : δ ∈ P) (π : Pool) : δ.apply (saturate P π) ⊆ saturate P π := by
  cases δ with
  | exclusive η η₁ op η₂ => exact absurd trivial (hP _ hδ)
  | inclusive η η₁ op η₂ =>
    rintro i ⟨i₁, hi₁, i₂, hi₂, hrest⟩
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hi₁
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hi₂
    refine Set.mem_iUnion.mpr ⟨max m n + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact apply_subset_applyRules (hP _ hδ) hδ _
      ⟨i₁, iterate_applyRules_mono P π (le_max_left m n) hm,
        i₂, iterate_applyRules_mono P π (le_max_right m n) hn, hrest⟩

/-- **Iterating inclusive rules does not depend on how they are listed.** If every rule of a list
$P$ is inclusive and a list $P'$ has the same members as $P$, in any order and with any
repetitions, then $\bigcup_n S[\![P]\!]^n \pi = \bigcup_n S[\![P']\!]^n \pi$ for every pool
$\pi$.

Source: derived here. -/
theorem saturate_eq_of_mem_iff {P P' : List Rule} (hP : ∀ δ ∈ P, ¬δ.IsExclusive)
    (h : ∀ δ, δ ∈ P ↔ δ ∈ P') (π : Pool) : saturate P π = saturate P' π := by
  have hP' : ∀ δ ∈ P', ¬δ.IsExclusive := fun δ hδ ↦ hP δ ((h δ).2 hδ)
  exact Set.Subset.antisymm
    (saturate_subset_of_closed hP
      (fun δ hδ ↦ apply_saturate_subset hP' ((h δ).1 hδ) π) (subset_saturate _ _))
    (saturate_subset_of_closed hP'
      (fun δ hδ ↦ apply_saturate_subset hP ((h δ).2 hδ) π) (subset_saturate _ _))

/-- **Specifications.** A data-free nfer specification is a finite list of rules.

Source: Sean Kauffman, Kim Guldstrand Larsen and Martin Zimmermann, *The Complexity of Data-Free
Nfer*, arXiv:2407.03155v4 (2026), Section 2.1, p. 3 (a specification is a finite list of rules).
That version revises and extends their paper in Runtime Verification (RV 2024), Lecture Notes in
Computer Science 15191, Springer, 2024, pp. 174–191. -/
abbrev Specification : Type := List Rule

namespace Specification

/-- **Dependency graph.** For a specification $D = \delta_0 \cdots \delta_{n-1}$, the dependency
graph $G(D)$ has the positions $0, \dots, n - 1$ of $D$ as vertices and an edge from $j$ to $k$
exactly when the identifier on the left-hand side of $\delta_j$ appears on the right-hand side of
$\delta_k$.

Source: Sean Kauffman, Kim Guldstrand Larsen and Martin Zimmermann, *The Complexity of Data-Free
Nfer*, arXiv:2407.03155v4 (2026), Section 2.2, p. 5 (the graph $G(D)$ of a specification). That
version revises and extends their paper in Runtime Verification (RV 2024), Lecture Notes in Computer
Science 15191, Springer, 2024, pp. 174–191. -/
def DependencyEdge (D : Specification) (j k : Fin D.length) : Prop :=
  (D.get j).lhs ∈ (D.get k).rhs

/-- **Well-formed specifications.** A specification $D$ is well formed when no exclusive rule of
$D$ lies on a cycle of its dependency graph $G(D)$: for every position $j$ of an exclusive rule
of $D$ there is no path of positive length from $j$ to $j$ in $G(D)$ (a self-loop is such a
path).

Source: Sean Kauffman, Kim Guldstrand Larsen and Martin Zimmermann, *The Complexity of Data-Free
Nfer*, arXiv:2407.03155v4 (2026), Section 2.2, p. 5 (after Example 1: exclusive rules may not lie on
cycles). That version revises and extends their paper in Runtime Verification (RV 2024), Lecture
Notes in Computer Science 15191, Springer, 2024, pp. 174–191. -/
def WellFormed (D : Specification) : Prop :=
  ∀ j, (D.get j).IsExclusive → ¬Relation.TransGen D.DependencyEdge j j

/-- **Evaluation orders.** A list $B_1 \cdots B_\ell$ of lists of positions of a specification
$D$ is an evaluation order of $D$ when:
* every position of $D$ occurs exactly once in the concatenation $B_1 \cdots B_\ell$;
* every $B_a$ is nonempty and, for every $j \in B_a$, a position $k$ lies in $B_a$ exactly when
  $k$ is reachable from $j$ and $j$ is reachable from $k$ in $G(D)$ by paths of length zero or
  more, so that $B_1, \dots, B_\ell$ are the strongly connected components of $G(D)$;
* for $a < b$, $G(D)$ has no edge from a position in $B_b$ to a position in $B_a$, so that the
  components are listed in topological order.

The order of the positions inside each $B_a$ is arbitrary.

Source: Sean Kauffman, Kim Guldstrand Larsen and Martin Zimmermann, *The Complexity of Data-Free
Nfer*, arXiv:2407.03155v4 (2026), Section 2.2, p. 5 (the strongly connected components of $G(D)$ in
topological order, in the definition of the semantics $T$). That version revises and extends their
paper in Runtime Verification (RV 2024), Lecture Notes in Computer Science 15191, Springer, 2024,
pp. 174–191. -/
def IsEvaluationOrder (D : Specification) (L : List (List (Fin D.length))) : Prop :=
  L.flatten.Perm (List.finRange D.length) ∧
    (∀ B ∈ L, B ≠ [] ∧ ∀ j ∈ B, ∀ k, k ∈ B ↔
      Relation.ReflTransGen D.DependencyEdge j k ∧ Relation.ReflTransGen D.DependencyEdge k j) ∧
    L.Pairwise fun B₁ B₂ ↦ ∀ j ∈ B₂, ∀ k ∈ B₁, ¬D.DependencyEdge j k

/-- **Evaluation along an evaluation order.** For a specification $D$, a list
$B_1 \cdots B_\ell$ of lists of positions of $D$ and a pool $\pi$, set $\pi_1 = \pi$ and
$\pi_{a + 1} = \bigcup_{n \in \mathbb{N}} S[\![D_a]\!]^n \pi_a$, where $D_a$ lists the rules of $D$
at the positions in $B_a$, in the order of $B_a$; the evaluation is $\pi_{\ell + 1}$.

Source: Sean Kauffman, Kim Guldstrand Larsen and Martin Zimmermann, *The Complexity of Data-Free
Nfer*, arXiv:2407.03155v4 (2026), Section 2.2, p. 5 (the semantics $T$ of a specification). That
version revises and extends their paper in Runtime Verification (RV 2024), Lecture Notes in Computer
Science 15191, Springer, 2024, pp. 174–191. -/
def evaluate (D : Specification) : List (List (Fin D.length)) → Pool → Pool
  | [], π => π
  | B :: L, π => D.evaluate L (saturate (B.map D.get) π)

/-- **Every specification has an evaluation order.** For every specification $D$ there is a list
of lists of positions of $D$ that is an evaluation order of $D$.

Source: derived here. Sean Kauffman, Kim Guldstrand Larsen and Martin Zimmermann, *The
Complexity of Data-Free Nfer*, arXiv:2407.03155v4 (2026), Section 2.2, p. 5, define the semantics
$T$ along a topological sort of the strongly connected components of $G(D)$; that such a sort
exists is proved here. -/
theorem exists_isEvaluationOrder (D : Specification) : ∃ L, D.IsEvaluationOrder L := by
  classical
  let R := Relation.ReflTransGen D.DependencyEdge
  -- The number of positions from which a position is reachable grows along paths, and strictly
  -- unless the path can be reversed.
  let key : Fin D.length → ℕ := fun v ↦ (Finset.univ.filter fun u ↦ R u v).card
  have key_le : ∀ u v, R u v → key u ≤ key v := fun u v huv ↦
    Finset.card_le_card fun w hw ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hw.trans huv
  have of_key_eq : ∀ u v, R u v → key u = key v → R v u := by
    intro u v huv hk
    have hsub : (Finset.univ.filter fun w ↦ R w u) ⊆ Finset.univ.filter fun w ↦ R w v :=
      fun w hw ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact hw.trans huv
    have hv : v ∈ Finset.univ.filter fun w ↦ R w v :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    rw [← Finset.eq_of_subset_of_card_le hsub hk.symm.le] at hv
    exact (Finset.mem_filter.mp hv).2
  -- Each strongly connected component is represented by its least position.
  let IsRep : Fin D.length → Prop := fun r ↦ ∀ k, R r k → R k r → r ≤ k
  have exists_rep : ∀ k, ∃ r, IsRep r ∧ R r k ∧ R k r := by
    intro k
    let S := Finset.univ.filter fun w ↦ R k w ∧ R w k
    have hS : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl, .refl⟩⟩
    have hm := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    refine ⟨S.min' hS, fun w h₁ h₂ ↦ ?_, hm.2, hm.1⟩
    exact Finset.min'_le S w
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1.trans h₁, h₂.trans hm.2⟩)
  have rep_eq : ∀ r s, IsRep r → IsRep s → R r s → R s r → r = s := fun r s hr hs h₁ h₂ ↦
    le_antisymm (hr s h₁ h₂) (hs r h₂ h₁)
  let reps := (List.finRange D.length).filter fun r ↦ decide (IsRep r)
  let sorted := reps.mergeSort fun a b ↦ decide (key a ≤ key b)
  let block : Fin D.length → List (Fin D.length) := fun r ↦
    (List.finRange D.length).filter fun k ↦ decide (R r k ∧ R k r)
  have mem_sorted : ∀ r, r ∈ sorted ↔ IsRep r := fun r ↦ by
    simp only [sorted, reps, List.mem_mergeSort, List.mem_filter, List.mem_finRange,
      decide_eq_true_eq, true_and]
  have mem_block : ∀ r k, k ∈ block r ↔ R r k ∧ R k r := fun r k ↦ by
    simp only [block, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and]
  have sorted_nodup : sorted.Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr ((List.nodup_finRange _).filter _)
  have sorted_pairwise : sorted.Pairwise fun a b ↦ key a ≤ key b := by
    have := List.pairwise_mergeSort (le := fun a b ↦ decide (key a ≤ key b))
      (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (fun a b ↦ by simpa using Nat.le_total (key a) (key b)) reps
    exact this.imp fun h ↦ by simpa using h
  refine ⟨sorted.map block, ?_, ?_, ?_⟩
  · rw [List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange _)]
    · intro k
      simp only [List.mem_finRange, iff_true, List.mem_flatten, List.mem_map]
      obtain ⟨r, hr, h₁, h₂⟩ := exists_rep k
      exact ⟨block r, ⟨r, (mem_sorted r).2 hr, rfl⟩, (mem_block r k).2 ⟨h₁, h₂⟩⟩
    · refine List.nodup_flatten.mpr ⟨?_, ?_⟩
      · intro B hB
        obtain ⟨r, -, rfl⟩ := List.mem_map.mp hB
        exact (List.nodup_finRange _).filter _
      · refine List.pairwise_map.mpr (sorted_nodup.imp_of_mem ?_)
        intro r s hr hs hrs k hkr hks
        obtain ⟨a₁, a₂⟩ := (mem_block r k).1 hkr
        obtain ⟨b₁, b₂⟩ := (mem_block s k).1 hks
        exact hrs (rep_eq r s ((mem_sorted r).1 hr) ((mem_sorted s).1 hs) (a₁.trans b₂)
          (b₁.trans a₂))
  · intro B hB
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hB
    refine ⟨List.ne_nil_of_mem ((mem_block r r).2 ⟨.refl, .refl⟩), fun j hj k ↦ ?_⟩
    obtain ⟨hrj, hjr⟩ := (mem_block r j).1 hj
    rw [mem_block]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨hjr.trans h₁, h₂.trans hrj⟩,
      fun ⟨h₁, h₂⟩ ↦ ⟨hrj.trans h₁, h₂.trans hjr⟩⟩
  · refine List.pairwise_map.mpr ((sorted_pairwise.and sorted_nodup).imp_of_mem ?_)
    intro r s hr hs hrs j hj k hk hjk
    obtain ⟨hsj, -⟩ := (mem_block s j).1 hj
    obtain ⟨-, hkr⟩ := (mem_block r k).1 hk
    have hsr : R s r := hsj.trans (Relation.ReflTransGen.head hjk hkr)
    have hk' : key s = key r := le_antisymm (key_le s r hsr) hrs.1
    exact hrs.2 (rep_eq r s ((mem_sorted r).1 hr) ((mem_sorted s).1 hs)
      (of_key_eq s r hsr hk') hsr)

/-- A block: a nonempty list, without repetitions, of the positions of one strongly connected
component of the dependency graph. -/
private def IsBlock (D : Specification) (B : List (Fin D.length)) : Prop :=
  B ≠ [] ∧ B.Nodup ∧ ∀ j ∈ B, ∀ k, k ∈ B ↔
    Relation.ReflTransGen D.DependencyEdge j k ∧ Relation.ReflTransGen D.DependencyEdge k j

/-- In a well-formed specification, a block holding an exclusive rule holds nothing else. -/
private theorem IsBlock.eq_singleton {D : Specification} (hD : D.WellFormed)
    {B : List (Fin D.length)} (hB : D.IsBlock B) {j : Fin D.length} (hj : j ∈ B)
    (hex : (D.get j).IsExclusive) : B = [j] := by
  have hall : ∀ k ∈ B, k = j := by
    intro k hk
    by_contra hne
    obtain ⟨h₁, h₂⟩ := (hB.2.2 j hj k).1 hk
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp h₁ with h | h
    · exact hne h
    · exact hD j hex (h.trans_left h₂)
  have hrep : B = List.replicate B.length j := List.eq_replicate_iff.mpr ⟨rfl, hall⟩
  have hlen : B.length ≤ 1 := by
    have h := hB.2.1
    rw [hrep] at h
    exact List.nodup_replicate.mp h
  have hpos : 0 < B.length := List.length_pos_iff.mpr hB.1
  rw [hrep, show B.length = 1 by omega]
  rfl

/-- In a well-formed specification, two blocks with the same positions are iterated to the same
fixed point. -/
private theorem saturate_block_eq {D : Specification} (hD : D.WellFormed)
    {B B' : List (Fin D.length)} (hB : D.IsBlock B) (hB' : D.IsBlock B')
    (h : ∀ k, k ∈ B ↔ k ∈ B') (π : Pool) :
    saturate (B.map D.get) π = saturate (B'.map D.get) π := by
  by_cases hex : ∃ j ∈ B, (D.get j).IsExclusive
  · obtain ⟨j, hj, hjex⟩ := hex
    rw [hB.eq_singleton hD hj hjex, hB'.eq_singleton hD ((h j).1 hj) hjex]
  · push Not at hex
    refine saturate_eq_of_mem_iff ?_ ?_ π
    · intro δ hδ
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hδ
      exact hex j hj
    · intro δ
      simp only [List.mem_map]
      exact ⟨fun ⟨j, hj, e⟩ ↦ ⟨j, (h j).1 hj, e⟩, fun ⟨j, hj, e⟩ ↦ ⟨j, (h j).2 hj, e⟩⟩

/-- A block with no edge to or from the blocks before it can be evaluated first. -/
private theorem evaluate_append_cons {D : Specification} (M₁ : List (List (Fin D.length)))
    (B : List (Fin D.length)) (M₂ : List (List (Fin D.length)))
    (h : ∀ C ∈ M₁, (∀ y ∈ C, ∀ x ∈ B, ¬D.DependencyEdge y x) ∧
      ∀ x ∈ B, ∀ y ∈ C, ¬D.DependencyEdge x y) (π : Pool) :
    D.evaluate (M₁ ++ B :: M₂) π = D.evaluate (B :: (M₁ ++ M₂)) π := by
  induction M₁ generalizing π with
  | nil => rfl
  | cons C M₁ ih =>
    obtain ⟨h₁, h₂⟩ := h C List.mem_cons_self
    have comm : saturate (B.map D.get) (saturate (C.map D.get) π) =
        saturate (C.map D.get) (saturate (B.map D.get) π) := by
      refine saturate_saturate_comm ?_ ?_ π
      · intro δ hδ δ' hδ'
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hδ
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hδ'
        exact h₂ x hx y hy
      · intro δ hδ δ' hδ'
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hδ
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hδ'
        exact h₁ y hy x hx
    simp only [List.cons_append, evaluate]
    rw [ih (fun C' hC' ↦ h C' (List.mem_cons_of_mem _ hC'))]
    simp only [evaluate]
    rw [comm]

private theorem evaluate_eq_aux {D : Specification} (hD : D.WellFormed) :
    ∀ (L M : List (List (Fin D.length))) (π : Pool), (∀ B ∈ L, D.IsBlock B) →
      (∀ B ∈ M, D.IsBlock B) → L.flatten.Nodup → L.flatten.Perm M.flatten →
      (L.Pairwise fun B₁ B₂ ↦ ∀ j ∈ B₂, ∀ k ∈ B₁, ¬D.DependencyEdge j k) →
      (M.Pairwise fun B₁ B₂ ↦ ∀ j ∈ B₂, ∀ k ∈ B₁, ¬D.DependencyEdge j k) →
      D.evaluate L π = D.evaluate M π := by
  intro L
  induction L with
  | nil =>
    intro M π _ hM _ hperm _ _
    cases M with
    | nil => rfl
    | cons B M =>
      exfalso
      obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ (hM B List.mem_cons_self).1
      have hjM : j ∈ (B :: M).flatten := List.mem_flatten.mpr ⟨B, List.mem_cons_self, hj⟩
      simpa using hperm.symm.subset hjM
  | cons B L ih =>
    intro M π hL hM hnd hperm htL htM
    have hB := hL B List.mem_cons_self
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hB.1
    have hjM : j ∈ M.flatten :=
      hperm.subset (List.mem_flatten.mpr ⟨B, List.mem_cons_self, hj⟩)
    obtain ⟨B', hB'M, hjB'⟩ := List.mem_flatten.mp hjM
    obtain ⟨M₁, M₂, rfl⟩ := List.append_of_mem hB'M
    have hB' := hM B' hB'M
    have hsame : ∀ k, k ∈ B ↔ k ∈ B' := fun k ↦ (hB.2.2 j hj k).trans (hB'.2.2 j hjB' k).symm
    have hdisj : ∀ C ∈ M₁, List.Disjoint C B' := by
      intro C hC
      have hpw := (List.nodup_flatten.mp (hperm.nodup_iff.mp hnd)).2
      exact (List.pairwise_append.mp hpw).2.2 C hC B' List.mem_cons_self
    have hind : ∀ C ∈ M₁, (∀ y ∈ C, ∀ x ∈ B', ¬D.DependencyEdge y x) ∧
        ∀ x ∈ B', ∀ y ∈ C, ¬D.DependencyEdge x y := by
      intro C hC
      refine ⟨fun y hy x hx hyx ↦ ?_,
        fun x hx y hy ↦ (List.pairwise_append.mp htM).2.2 C hC B' List.mem_cons_self x hx y hy⟩
      have hyB : y ∉ B := fun hyB ↦ hdisj C hC hy ((hsame y).1 hyB)
      have hyL : y ∈ (B :: L).flatten :=
        hperm.symm.subset (List.mem_flatten.mpr ⟨C, List.mem_append_left _ hC, hy⟩)
      obtain ⟨C', hC', hyC'⟩ := List.mem_flatten.mp hyL
      rcases List.mem_cons.mp hC' with rfl | hC'L
      · exact hyB hyC'
      · exact (List.pairwise_cons.mp htL).1 C' hC'L y hyC' x ((hsame x).2 hx) hyx
    rw [evaluate_append_cons M₁ B' M₂ hind π]
    simp only [evaluate]
    rw [saturate_block_eq hD hB hB' hsame π]
    refine ih _ _ (fun C hC ↦ hL C (List.mem_cons_of_mem _ hC)) (fun C hC ↦ hM C ?_) ?_ ?_
      (List.pairwise_cons.mp htL).2 (htM.sublist ?_)
    · rcases List.mem_append.mp hC with hC | hC
      · exact List.mem_append_left _ hC
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hC)
    · rw [List.flatten_cons] at hnd
      exact (List.nodup_append.mp hnd).2.1
    · have hBB' : B.Perm B' := (List.perm_ext_iff_of_nodup hB.2.1 hB'.2.1).mpr hsame
      have h₂ : (M₁ ++ B' :: M₂).flatten.Perm (B' ++ (M₁ ++ M₂).flatten) := by
        simp only [List.flatten_append, List.flatten_cons]
        exact List.perm_append_comm_assoc _ _ _
      rw [List.flatten_cons] at hperm
      exact (List.perm_append_left_iff B).mp (hperm.trans (h₂.trans (hBB'.symm.append_right _)))
    · exact List.Sublist.append_left (List.sublist_cons_self _ _) _

/-- **Evaluation does not depend on the evaluation order.** Let $D$ be a well-formed
specification: no exclusive rule of $D$ lies on a cycle of its dependency graph. For any two
evaluation orders $L$ and $L'$ of $D$ and every pool $\pi$, the evaluations of $D$ along $L$ and
along $L'$ from $\pi$ are equal.

Source: derived here. Sean Kauffman, Kim Guldstrand Larsen and Martin Zimmermann, *The
Complexity of Data-Free Nfer*, arXiv:2407.03155v4 (2026), Section 2.2, p. 5, define the semantics
$T$ along a topological sort of the strongly connected components of $G(D)$ that they do not fix,
and explain why exclusive rules must not lie on cycles; that the result then does not depend on the
sort is proved here. -/
theorem evaluate_eq_of_wellFormed {D : Specification} (hD : D.WellFormed)
    {L L' : List (List (Fin D.length))} (hL : D.IsEvaluationOrder L)
    (hL' : D.IsEvaluationOrder L') (π : Pool) : D.evaluate L π = D.evaluate L' π := by
  have blocks : ∀ {L : List (List (Fin D.length))}, D.IsEvaluationOrder L →
      ∀ B ∈ L, D.IsBlock B := fun {L} hL B hB ↦ ⟨(hL.2.1 B hB).1,
    (hL.1.nodup_iff.mpr (List.nodup_finRange _)).sublist (List.sublist_flatten_of_mem hB),
    (hL.2.1 B hB).2⟩
  exact evaluate_eq_aux hD L L' π (blocks hL) (blocks hL')
    (hL.1.nodup_iff.mpr (List.nodup_finRange _)) (hL.1.trans hL'.1.symm) hL.2.2 hL'.2.2

end Specification

/-! ### Traces and satisfiability -/

/-- **Events.** An event $(\eta, t)$ consists of an identifier $\eta \in \mathbb{N}$ and a
timestamp $t \in \mathbb{N}$.

Source: Sean Kauffman, Kim Guldstrand Larsen and Martin Zimmermann, *The Complexity of Data-Free
Nfer*, arXiv:2407.03155v4 (2026), Section 2, p. 3 (events). That version revises and extends their
paper in Runtime Verification (RV 2024), Lecture Notes in Computer Science 15191, Springer, 2024,
pp. 174–191. -/
structure Event where
  /-- The identifier $\eta$ of the event. -/
  id : ℕ
  /-- The timestamp $t$ of the event. -/
  time : ℕ

/-- **Traces.** A finite sequence of events $(\eta_0, t_0) \cdots (\eta_{m-1}, t_{m-1})$ is a
trace when its timestamps are nondecreasing: $t_a \le t_b$ for all $a < b$.

Source: Sean Kauffman, Kim Guldstrand Larsen and Martin Zimmermann, *The Complexity of Data-Free
Nfer*, arXiv:2407.03155v4 (2026), Section 2, p. 3 (traces). That version revises and extends their
paper in Runtime Verification (RV 2024), Lecture Notes in Computer Science 15191, Springer, 2024,
pp. 174–191. -/
def IsTrace (τ : List Event) : Prop :=
  τ.Pairwise fun e e' ↦ e.time ≤ e'.time

/-- **The pool of a trace.** The pool of the zero-length intervals $(\eta, t, t)$ for the events
$(\eta, t)$ of a finite sequence of events $\tau$.

Source: Sean Kauffman, Kim Guldstrand Larsen and Martin Zimmermann, *The Complexity of Data-Free
Nfer*, arXiv:2407.03155v4 (2026), Section 2.2, p. 5 (a trace is turned into the pool of the
intervals $(\eta, t, t)$). That version revises and extends their paper in Runtime Verification (RV
2024), Lecture Notes in Computer Science 15191, Springer, 2024, pp. 174–191. -/
def initialPool (τ : List Event) : Pool :=
  {i | ∃ e ∈ τ, i.id = e.id ∧ i.fst = e.time ∧ i.snd = e.time}

/-- **Satisfiability.** A specification $D$ is satisfiable for the input identifiers listed in
$\Sigma'$ and the target identifier $\eta_T$ when there is a nonempty trace $\tau$ whose events
all have identifiers in $\Sigma'$ such that, for every evaluation order $L$ of $D$, the
evaluation of $D$ along $L$ from the pool of $\tau$ contains an interval $i$ with
$\mathrm{id}(i) = \eta_T$.

Source: Sean Kauffman, Kim Guldstrand Larsen and Martin Zimmermann, *The Complexity of Data-Free
Nfer*, arXiv:2407.03155v4 (2026), Section 3, p. 5 (the satisfiability problem). That version revises
and extends their paper in Runtime Verification (RV 2024), Lecture Notes in Computer Science 15191,
Springer, 2024, pp. 174–191. -/
def Specification.Satisfiable (D : Specification) (inputs : List ℕ) (target : ℕ) : Prop :=
  ∃ τ : List Event, τ ≠ [] ∧ IsTrace τ ∧ (∀ e ∈ τ, e.id ∈ inputs) ∧
    ∀ L, D.IsEvaluationOrder L → ∃ i ∈ D.evaluate L (initialPool τ), i.id = target

/-- **Satisfiability along one evaluation order.** Let $D$ be a well-formed specification (no
exclusive rule of $D$ lies on a cycle of its dependency graph) and $L$ an evaluation order of $D$.
Then $D$ is satisfiable for the input identifiers listed in $\Sigma'$ and the target identifier
$\eta_T$ exactly when there is a nonempty trace $\tau$ whose events all have identifiers in
$\Sigma'$ such that the evaluation of $D$ along $L$ from the pool of $\tau$ contains an interval
$i$ with $\mathrm{id}(i) = \eta_T$.

Source: derived here, for the satisfiability problem of Sean Kauffman, Kim Guldstrand Larsen and
Martin Zimmermann, *The Complexity of Data-Free Nfer*, arXiv:2407.03155v4 (2026), Section 3,
p. 5. -/
theorem Specification.satisfiable_iff_of_isEvaluationOrder {D : Specification}
    (hD : D.WellFormed) {L : List (List (Fin D.length))} (hL : D.IsEvaluationOrder L)
    (inputs : List ℕ) (target : ℕ) :
    D.Satisfiable inputs target ↔ ∃ τ : List Event, τ ≠ [] ∧ IsTrace τ ∧
      (∀ e ∈ τ, e.id ∈ inputs) ∧ ∃ i ∈ D.evaluate L (initialPool τ), i.id = target := by
  constructor
  · rintro ⟨τ, hne, htr, hin, h⟩
    exact ⟨τ, hne, htr, hin, h L hL⟩
  · rintro ⟨τ, hne, htr, hin, h⟩
    refine ⟨τ, hne, htr, hin, fun L' hL' ↦ ?_⟩
    rw [Specification.evaluate_eq_of_wellFormed hD hL' hL]
    exact h

end Cslib.Nfer
