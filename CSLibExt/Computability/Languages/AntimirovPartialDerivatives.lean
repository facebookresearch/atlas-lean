/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Antimirov partial derivatives
-/
module

public import Mathlib.Computability.MyhillNerode
public import Mathlib.Computability.NFA
public import Mathlib.Computability.RegularExpressions
public import Mathlib.Data.Set.Finite.Basic

/-!
# Antimirov partial derivatives of regular expressions

V. Antimirov's partial derivatives, as T. Nipkow and D. Traytel present them (Section 4.2 of the
paper cited below). For a Mathlib `RegularExpression α` over an alphabet with decidable equality,
`r.pder a` is the finite set of partial derivatives of `r` with respect to the letter `a`. The
union of their languages is the language of the Brzozowski derivative `RegularExpression.deriv`,
which is the left quotient `Language.leftQuotient r.matches' [a]`. The sets of partial derivatives
reached from `{r}` along words are finitely many, so they are the states of an automaton for
`r.matches'`.

## Main definitions

* `RegularExpression.pder r a`: the partial derivatives, by structural recursion on `r`. The
  set `R ⊙ s = {t * s | t ∈ R}` of the definition is `R.image (· * s)`. They are finsets, through
  the `DecidableEq (RegularExpression α)` instance derived here.

## Main results

* `RegularExpression.iSup_matches'_pder`: the union of the languages of the partial derivatives
  of `r` with respect to `a` is the language of the Brzozowski derivative `r.deriv a`.
* `RegularExpression.iSup_matches'_pder_eq_leftQuotient`: the characteristic property, that
  union is the left quotient of `r.matches'` by `a`.
* `RegularExpression.finite_range_foldl_biUnion_pder`: starting from `{r}` and replacing a set
  `R` by the union of the partial derivatives of its elements, letter by letter along a word,
  reaches only finitely many sets. Every set reached lies in one finite set, built by structural
  recursion on `r`.
* `RegularExpression.pder_automaton_accepts_and_finite`: the automaton with regular expressions
  as states, start state `r`, a transition from `s` to each `t ∈ s.pder a` on `a`, and accepting
  states the `s` with `s.matchEpsilon`, accepts `r.matches'` and reaches finitely many states;
  so does the deterministic automaton that Mathlib's subset construction `NFA.toDFA` gives.

Along the way: `RegularExpression.matchEpsilon_iff` (`matchEpsilon` tests for the empty word)
and `RegularExpression.matches'_deriv` (the language of the Brzozowski derivative is the left
quotient).

## References

* T. Nipkow and D. Traytel, *Unified decision procedures for regular expression equivalence*,
  Interactive Theorem Proving (ITP 2014), Lecture Notes in Computer Science 8558, Springer,
  2014, Sections 4, 4.1 and 4.2.
* V. Antimirov, *Partial derivatives of regular expressions and finite automaton
  constructions*, Theoretical Computer Science 155 (1996).
-/

@[expose] public section

namespace RegularExpression

variable {α : Type*}

-- Mathlib's `RegularExpression` has no `DecidableEq` instance; partial derivatives are finsets,
-- which need one. An instance that Mathlib or CSLib provides later should replace this one.
deriving instance DecidableEq for RegularExpression

theorem matchEpsilon_iff : ∀ r : RegularExpression α, r.matchEpsilon ↔ [] ∈ r.matches'
  | 0 => by simp [matchEpsilon]
  | 1 => by simp [matchEpsilon]
  | char a => by
    simp only [matchEpsilon, Bool.false_eq_true, false_iff, matches'_char]
    exact fun h ↦ List.cons_ne_nil a [] (show ([] : List α) = [a] from h).symm
  | r + s => by simp [matchEpsilon, matchEpsilon_iff r, matchEpsilon_iff s, Language.mem_add]
  | r * s => by simp [matchEpsilon, matchEpsilon_iff r, matchEpsilon_iff s, Language.mem_mul]
  | star r => by simp [matchEpsilon, Language.nil_mem_kstar]

section pder

variable [DecidableEq α]

/-- **Antimirov partial derivatives.** For a regular expression $r$ over an alphabet $\alpha$
with decidable equality and a letter $a \in \alpha$, the partial derivative
$\mathrm{pder}_a\,r$ is the finite set of regular expressions defined by structural recursion
on $r$: $\mathrm{pder}_a\,0 = \mathrm{pder}_a\,1 = \emptyset$; for a letter $b$,
$\mathrm{pder}_a\,b = \{1\}$ if $b = a$ and $\emptyset$ otherwise;
$\mathrm{pder}_a(r + s) = \mathrm{pder}_a\,r \cup \mathrm{pder}_a\,s$;
$\mathrm{pder}_a(r \cdot s) = (\mathrm{pder}_a\,r \odot s) \cup \mathrm{pder}_a\,s$ if
$\mathrm{matchEpsilon}(r)$ and $\mathrm{pder}_a\,r \odot s$ otherwise; and
$\mathrm{pder}_a(r^*) = \mathrm{pder}_a\,r \odot r^*$. Here
$R \odot s = \{t \cdot s : t \in R\}$, and $\mathrm{matchEpsilon}(r)$ holds exactly when the
empty word belongs to the language $L(r)$ of $r$.

Source: T. Nipkow and D. Traytel, "Unified decision procedures for regular expression
equivalence", Interactive Theorem Proving (ITP 2014), Lecture Notes in Computer Science 8558,
Springer, 2014, Section 4.2 (the definition of pder), crediting V. Antimirov, "Partial
derivatives of regular expressions and finite automaton constructions", Theoretical Computer
Science 155 (1996). -/
def pder : RegularExpression α → α → Finset (RegularExpression α)
  | 0, _ => ∅
  | 1, _ => ∅
  | char b, a => if b = a then {1} else ∅
  | r + s, a => pder r a ∪ pder s a
  | r * s, a =>
    if r.matchEpsilon then (pder r a).image (· * s) ∪ pder s a else (pder r a).image (· * s)
  | star r, a => (pder r a).image (· * star r)

@[simp]
theorem pder_zero (a : α) : pder 0 a = ∅ :=
  rfl

@[simp]
theorem pder_one (a : α) : pder 1 a = ∅ :=
  rfl

theorem pder_char (b a : α) : pder (char b) a = if b = a then {1} else ∅ :=
  rfl

@[simp]
theorem pder_char_self (a : α) : pder (char a) a = {1} :=
  ite_eq_left rfl

@[simp]
theorem pder_char_of_ne {a b : α} (h : a ≠ b) : pder (char a) b = ∅ :=
  ite_eq_right h

@[simp]
theorem pder_add (r s : RegularExpression α) (a : α) : pder (r + s) a = pder r a ∪ pder s a :=
  rfl

theorem pder_mul (r s : RegularExpression α) (a : α) :
    pder (r * s) a =
      if r.matchEpsilon then (pder r a).image (· * s) ∪ pder s a else (pder r a).image (· * s) :=
  rfl

@[simp]
theorem pder_star (r : RegularExpression α) (a : α) :
    pder (star r) a = (pder r a).image (· * star r) :=
  rfl

/-! ## The characteristic property -/

theorem matches'_deriv (r : RegularExpression α) (a : α) :
    (r.deriv a).matches' = r.matches'.leftQuotient [a] := by
  ext x
  rw [Language.mem_leftQuotient, ← rmatch_iff_matches', ← rmatch_iff_matches']
  rfl

/-- **Partial derivatives and the Brzozowski derivative have the same language.** For a regular
expression $r$ over an alphabet with decidable equality and a letter $a$, the union of the
languages of the partial derivatives of $r$ with respect to $a$ is the language of the Brzozowski
derivative $\partial_a r$ of $r$ with respect to $a$:
$\bigcup_{s \in \mathrm{pder}_a r} L(s) = L(\partial_a r)$.

Source: T. Nipkow and D. Traytel, "Unified decision procedures for regular expression
equivalence", Interactive Theorem Proving (ITP 2014), Lecture Notes in Computer Science 8558,
Springer, 2014, Sections 4.1 and 4.2 (the characteristic properties of derivatives and of partial
derivatives, which this combines). -/
theorem iSup_matches'_pder (r : RegularExpression α) (a : α) :
    ⨆ s ∈ r.pder a, s.matches' = (r.deriv a).matches' := by
  ext x
  simp only [Language.mem_iSup, exists_prop]
  induction r generalizing x with
  | zero => simp
  | epsilon => simp
  | char b =>
    by_cases h : b = a
    · subst h
      simp
    · simp [pder_char_of_ne h, deriv_char_of_ne h]
  | plus r s ihr ihs =>
    simp only [plus_def, pder_add, deriv_add, matches'_add, Language.mem_add, Finset.mem_union,
      or_and_right, exists_or, ihr, ihs]
  | comp r s ihr ihs =>
    have himage : (∃ t, t ∈ (r.pder a).image (· * s) ∧ x ∈ t.matches') ↔
        x ∈ (r.deriv a * s).matches' := by
      simp only [Finset.mem_image, matches'_mul, Language.mem_mul, ← ihr]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, u, hu, v, hv, rfl⟩
        exact ⟨u, ⟨t, ht, hu⟩, v, hv, rfl⟩
      · rintro ⟨u, ⟨t, ht, hu⟩, v, hv, rfl⟩
        exact ⟨t * s, ⟨t, ht, rfl⟩, u, hu, v, hv, rfl⟩
    rw [comp_def, pder_mul]
    simp only [deriv]
    split_ifs
    · simp only [Finset.mem_union, or_and_right, exists_or, himage, ihs, matches'_add,
        Language.mem_add]
    · exact himage
  | star r ih =>
    simp only [pder_star, deriv_star, Finset.mem_image, matches'_mul, Language.mem_mul, ← ih]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, u, hu, v, hv, rfl⟩
      exact ⟨u, ⟨t, ht, hu⟩, v, hv, rfl⟩
    · rintro ⟨u, ⟨t, ht, hu⟩, v, hv, rfl⟩
      exact ⟨t * star r, ⟨t, ht, rfl⟩, u, hu, v, hv, rfl⟩

/-- **Characteristic property of partial derivatives.** For a regular expression $r$ over an
alphabet with decidable equality and a letter $a$, the left quotient
$a^{-1}L(r) = \{x : ax \in L(r)\}$ of the language of $r$ is the union of the languages of the
partial derivatives of $r$ with respect to $a$:
$a^{-1}L(r) = \bigcup_{s \in \mathrm{pder}_a r} L(s)$.

Source: T. Nipkow and D. Traytel, "Unified decision procedures for regular expression
equivalence", Interactive Theorem Proving (ITP 2014), Lecture Notes in Computer Science 8558,
Springer, 2014, Section 4.2 (the characteristic property of partial derivatives), crediting
V. Antimirov, "Partial derivatives of regular expressions and finite automaton constructions",
Theoretical Computer Science 155 (1996). -/
theorem iSup_matches'_pder_eq_leftQuotient (r : RegularExpression α) (a : α) :
    ⨆ s ∈ r.pder a, s.matches' = r.matches'.leftQuotient [a] := by
  rw [iSup_matches'_pder, matches'_deriv]

theorem cons_mem_matches'_iff_exists_pder {r : RegularExpression α} {a : α} {x : List α} :
    a :: x ∈ r.matches' ↔ ∃ s ∈ r.pder a, x ∈ s.matches' := by
  rw [← List.singleton_append, ← Language.mem_leftQuotient, ← iSup_matches'_pder_eq_leftQuotient]
  simp only [Language.mem_iSup, exists_prop]

/-! ## Finitely many sets of partial derivatives -/

-- A finite set that contains every partial derivative of `r` by a letter, and every partial
-- derivative by a letter of one of its elements.
private def pderClosure : RegularExpression α → Finset (RegularExpression α)
  | 0 => ∅
  | 1 => ∅
  | char _ => {1}
  | r + s => pderClosure r ∪ pderClosure s
  | r * s => (pderClosure r).image (· * s) ∪ pderClosure s
  | star r => (pderClosure r).image (· * star r)

private theorem pder_subset_pderClosure (r : RegularExpression α) (a : α) :
    r.pder a ⊆ pderClosure r := by
  induction r with
  | zero => simp
  | epsilon => simp
  | char b =>
    rw [pder_char]
    split_ifs
    · exact subset_rfl
    · exact Finset.empty_subset _
  | plus r s ihr ihs => exact Finset.union_subset_union ihr ihs
  | comp r s ihr ihs =>
    rw [comp_def, pder_mul]
    split_ifs
    · exact Finset.union_subset_union (Finset.image_subset_image ihr) ihs
    · exact (Finset.image_subset_image ihr).trans Finset.subset_union_left
  | star r ih => exact Finset.image_subset_image ih

private theorem pder_subset_pderClosure_of_mem {r s : RegularExpression α}
    (hs : s ∈ pderClosure r) (a : α) : s.pder a ⊆ pderClosure r := by
  induction r generalizing s with
  | zero => simp [pderClosure] at hs
  | epsilon => simp [pderClosure] at hs
  | char b =>
    rw [show pderClosure (char b) = {1} from rfl, Finset.mem_singleton] at hs
    subst hs
    simp
  | plus r₁ r₂ ih₁ ih₂ =>
    rcases Finset.mem_union.1 hs with h | h
    · exact (ih₁ h).trans Finset.subset_union_left
    · exact (ih₂ h).trans Finset.subset_union_right
  | comp r₁ r₂ ih₁ ih₂ =>
    rcases Finset.mem_union.1 hs with h | h
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h
      have h₁ : (t.pder a).image (· * r₂) ⊆ pderClosure (comp r₁ r₂) :=
        (Finset.image_subset_image (ih₁ ht)).trans Finset.subset_union_left
      rw [pder_mul]
      split_ifs
      · exact Finset.union_subset h₁
          ((pder_subset_pderClosure r₂ a).trans Finset.subset_union_right)
      · exact h₁
    · exact (ih₂ h).trans Finset.subset_union_right
  | star r ih =>
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
    have h₁ : (t.pder a).image (· * star r) ⊆ pderClosure (star r) :=
      Finset.image_subset_image (ih ht)
    rw [pder_mul]
    split_ifs
    · exact Finset.union_subset h₁ (pder_subset_pderClosure (star r) a)
    · exact h₁

private theorem foldl_biUnion_pder_subset (r : RegularExpression α) :
    ∀ (w : List α) (R : Finset (RegularExpression α)), R ⊆ insert r (pderClosure r) →
      w.foldl (fun R a ↦ R.biUnion (·.pder a)) R ⊆ insert r (pderClosure r)
  | [], _, h => h
  | a :: w, R, h => by
    refine foldl_biUnion_pder_subset r w _ fun t ht ↦ ?_
    obtain ⟨s, hs, hts⟩ := Finset.mem_biUnion.1 ht
    refine Finset.mem_insert_of_mem ?_
    rcases Finset.mem_insert.1 (h hs) with rfl | hs'
    · exact pder_subset_pderClosure _ a hts
    · exact pder_subset_pderClosure_of_mem hs' a hts

/-- **Finitely many sets of partial derivatives.** Let $r$ be a regular expression over an
alphabet $\alpha$ with decidable equality. Start from the set $\{r\}$ and read a word
$w = a_1 \cdots a_n$ over $\alpha$ letter by letter, replacing the current finite set $R$ of
regular expressions by $\bigcup_{s \in R} \mathrm{pder}_{a_i} s$ at the $i$-th letter. Over all
words $w$ over $\alpha$, only finitely many sets are reached.

Source: T. Nipkow and D. Traytel, "Unified decision procedures for regular expression
equivalence", Interactive Theorem Proving (ITP 2014), Lecture Notes in Computer Science 8558,
Springer, 2014, Section 4.2 (the finiteness of the interpretation P), crediting V. Antimirov,
"Partial derivatives of regular expressions and finite automaton constructions", Theoretical
Computer Science 155 (1996). -/
theorem finite_range_foldl_biUnion_pder (r : RegularExpression α) :
    (Set.range fun w : List α ↦
      w.foldl (fun R a ↦ R.biUnion (·.pder a)) ({r} : Finset (RegularExpression α))).Finite := by
  refine (insert r (pderClosure r)).powerset.finite_toSet.subset ?_
  rintro _ ⟨w, rfl⟩
  exact Finset.mem_coe.2 (Finset.mem_powerset.2 (foldl_biUnion_pder_subset r w {r} (by simp)))

/-! ## The partial derivative automaton -/

private theorem mem_acceptsFrom_pder {S₀ : Set (RegularExpression α)} :
    ∀ (x : List α) (s : RegularExpression α),
      x ∈ ({ step := fun s a ↦ ↑(s.pder a), start := S₀, accept := {s | s.matchEpsilon} } :
        NFA α (RegularExpression α)).acceptsFrom {s} ↔ x ∈ s.matches'
  | [], s => by
    rw [NFA.nil_mem_acceptsFrom]
    simp [matchEpsilon_iff]
  | a :: x, s => by
    rw [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton, cons_mem_matches'_iff_exists_pder]
    simp only [NFA.mem_acceptsFrom]
    constructor
    · rintro ⟨q, hq, hqx⟩
      obtain ⟨t, ht, hqt⟩ := NFA.mem_evalFrom_iff_exists.1 hqx
      exact ⟨t, ht, (mem_acceptsFrom_pder x t).1 (NFA.mem_acceptsFrom.2 ⟨q, hq, hqt⟩)⟩
    · rintro ⟨t, ht, hxt⟩
      obtain ⟨q, hq, hqt⟩ := NFA.mem_acceptsFrom.1 ((mem_acceptsFrom_pder x t).2 hxt)
      exact ⟨q, hq, NFA.mem_evalFrom_iff_exists.2 ⟨t, ht, hqt⟩⟩

/-- **The partial derivative automaton.** Let $r$ be a regular expression over an alphabet
$\alpha$ with decidable equality, and let $M$ be the nondeterministic automaton whose states are
the regular expressions over $\alpha$, with the single start state $r$, a transition from $s$ to
$t$ on a letter $a$ whenever $t \in \mathrm{pder}_a s$, and accepting states the $s$ with
$\mathrm{matchEpsilon}(s)$. Then $M$ accepts exactly the language $L(r)$ of $r$, and only
finitely many states are reachable from $r$. The deterministic automaton that the subset
construction gives from $M$, whose states are the sets of regular expressions over $\alpha$,
also accepts exactly $L(r)$, and only finitely many of its states are reachable from its start
state $\{r\}$.

Source: T. Nipkow and D. Traytel, "Unified decision procedures for regular expression
equivalence", Interactive Theorem Proving (ITP 2014), Lecture Notes in Computer Science 8558,
Springer, 2014, Section 4 (partial derivatives as a nondeterministic automaton, or a
deterministic one after the subset construction) and Section 4.2 (the interpretation P),
crediting V. Antimirov, "Partial derivatives of regular expressions and finite automaton
constructions", Theoretical Computer Science 155 (1996). -/
theorem pder_automaton_accepts_and_finite (r : RegularExpression α) :
    let M : NFA α (RegularExpression α) :=
      { step := fun s a ↦ ↑(s.pder a), start := {r}, accept := {s | s.matchEpsilon} }
    M.accepts = r.matches' ∧ (⋃ w, M.eval w).Finite ∧
      M.toDFA.accepts = r.matches' ∧ (Set.range M.toDFA.eval).Finite := by
  intro M
  have hacc : M.accepts = r.matches' := Set.ext fun x ↦ mem_acceptsFrom_pder x r
  have heval : ∀ (w : List α) (R : Finset (RegularExpression α)),
      M.evalFrom R w = ↑(w.foldl (fun R a ↦ R.biUnion (·.pder a)) R) := by
    intro w
    induction w with
    | nil => intro R; rfl
    | cons a w ih =>
      intro R
      rw [NFA.evalFrom_cons, List.foldl_cons, ← ih]
      congr 1
      simp [NFA.stepSet, M]
  have hsub : ∀ w, M.eval w ⊆ ↑(insert r (pderClosure r)) := fun w ↦ by
    change M.evalFrom {r} w ⊆ _
    rw [← Finset.coe_singleton, heval]
    exact Finset.coe_subset.2 (foldl_biUnion_pder_subset r w {r} (by simp))
  refine ⟨hacc, (Finset.finite_toSet _).subset (Set.iUnion_subset hsub),
    by rw [NFA.toDFA_correct, hacc], ?_⟩
  have hrange : Set.range M.toDFA.eval =
      (fun R : Finset (RegularExpression α) ↦ (R : Set (RegularExpression α))) ''
        Set.range fun w : List α ↦
          w.foldl (fun R a ↦ R.biUnion (·.pder a)) ({r} : Finset (RegularExpression α)) := by
    ext S
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    refine exists_congr fun w ↦ ?_
    rw [← heval, Finset.coe_singleton]
    exact Iff.rfl
  rw [hrange]
  exact (finite_range_foldl_biUnion_pder r).image _

end pder

end RegularExpression
