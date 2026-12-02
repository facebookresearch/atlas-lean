/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Decidability.StringRewriting
public import CSLibExt.Foundations.Semantics.Rewriting.Confluence
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Tactic.Linarith

/-!
# String rewriting: weighted lexicographic order, critical pairs and Knuth–Bendix completion

A string rewriting system over an alphabet `α` is a set `R` of rules `(l, r)` of words; a step
replaces one occurrence of a left side `l` in a word by its right side `r` (`Step`). For a
finite list of rules this is `Cslib.Decidability.Rewriting.Step` (`step_setOf_mem_iff`).

* `WeightedLexGT ω r` compares words by their total weight `Σ ω`, and words of equal weight
  lexicographically by a relation `r` on letters. For a finite alphabet, positive weights and a
  strict total order `r` it is a reduction order: a strict total order
  (`weightedLexGT_isStrictTotalOrder`), compatible with concatenation (`WeightedLexGT.append`)
  and well-founded (`weightedLexGT_wellFounded`), as every letter weighs at least the least
  weight, which is positive. A rewriting system whose rules decrease in it terminates
  (`terminating_of_forall_weightedLexGT`).
* `CriticalPair R` lists the two results of rewriting a word in which two left sides overlap.
  There are two kinds of overlap: a nonempty suffix of one left side is a prefix of another, or
  one left side occurs inside another. The critical-pair lemma
  (`confluent_iff_criticalPair_join`): a terminating system is confluent if and only if the two
  words of each critical pair have a common reduct. Both kinds are needed: the rules
  `abc → d` and `b → e` have only trivial overlaps of the first kind, yet `abc` rewrites to the
  two irreducible words `d` and `aec`.
* `KnuthBendixStep gt` is one step of Knuth–Bendix completion: a critical pair without a common
  reduct is resolved by a new rule between reducts of its two words, oriented by `gt`. For `gt`
  the weighted lexicographic order `WeightedLexGT ω r` of a finite alphabet, positive weights
  and a strict total order `r`, a run that starts from the relations of a finite set `E`
  oriented by `gt` and stops yields a finite, terminating, confluent system with the Thue
  congruence of `E` (`knuthBendix_complete`). For an arbitrary relation `gt` no such
  conclusion is proved here.
* `exists_normalForm_isLeast`: for positive weights and a strict total order `r`, in a
  terminating, confluent system whose rules decrease in `WeightedLexGT ω r`, the words of a
  congruence class all reduce to one irreducible word, which is the least word of the class in
  that order and has the least weight there.

## References

* S. Bhatia, A. Egri-Nagy, S. Serdoz, C. E. Praeger, V. Gebhardt and A. Francis, *A
  path-deformation framework for determining weighted genome rearrangement distance*,
  arXiv:2008.05560 (2020), Section 5.
* R. V. Book and F. Otto, *String-Rewriting Systems*, Springer, 1993, §2.3 "Testing for Local
  Confluence" (critical pairs, including those of a left side inside another) and §2.4 "The
  Knuth–Bendix Completion Procedure".
* F. Baader and T. Nipkow, *Term Rewriting and All That*, Cambridge University Press, 1998,
  Lemma 2.7.2 (Newman's lemma, from CSLib).
-/

@[expose] public section

namespace Cslib.StringRewriting

open Relation

variable {α : Type*}

/-! ### Rewriting steps -/

/-- **One-step rewriting by a set of string rewriting rules.** For a set `R` of rules `(l, r)`
of words over `α`, a word `w` rewrites in one step to a word `w'` when `w = x l y` and
`w' = x r y` for a rule `(l, r)` of `R` and words `x` and `y`.

Source: S. Bhatia, A. Egri-Nagy, S. Serdoz, C. E. Praeger, V. Gebhardt and A. Francis, "A
path-deformation framework for determining weighted genome rearrangement distance",
arXiv:2008.05560 (2020), Section 5, where for a rule
`l → r` the word `u l v` rewrites to `u r v`. -/
inductive Step (R : Set (List α × List α)) : List α → List α → Prop
  | mk {l r : List α} (x y : List α) : (l, r) ∈ R → Step R (x ++ l ++ y) (x ++ r ++ y)

variable {R : Set (List α × List α)}

-- For a finite list of rules, `Step` is the one-step relation of
-- `Cslib.Decidability.Rewriting`.
theorem step_setOf_mem_iff (L : List (List α × List α)) {u v : List α} :
    Step {p | p ∈ L} u v ↔ Decidability.Rewriting.Step L u v := by
  constructor
  · rintro ⟨x, y, h⟩
    exact .mk x y h
  · rintro ⟨x, y, h⟩
    exact .mk x y h

theorem step_iff {u v : List α} :
    Step R u v ↔ ∃ x l r y, (l, r) ∈ R ∧ u = x ++ l ++ y ∧ v = x ++ r ++ y := by
  constructor
  · rintro ⟨x, y, h⟩
    exact ⟨x, _, _, y, h, rfl, rfl⟩
  · rintro ⟨x, l, r, y, h, rfl, rfl⟩
    exact .mk x y h

theorem Step.of_mem {l r : List α} (h : (l, r) ∈ R) : Step R l r := by
  simpa using Step.mk (R := R) [] [] h

theorem Step.mono {R' : Set (List α × List α)} (hR : R ⊆ R') {u v : List α} (h : Step R u v) :
    Step R' u v := by
  obtain ⟨x, y, hr⟩ := h
  exact .mk x y (hR hr)

theorem Step.append {u v : List α} (h : Step R u v) (p q : List α) :
    Step R (p ++ u ++ q) (p ++ v ++ q) := by
  obtain ⟨x, y, hr⟩ := h
  simpa only [List.append_assoc] using Step.mk (R := R) (p ++ x) (y ++ q) hr

theorem reflTransGen_step_append {u v : List α} (h : ReflTransGen (Step R) u v) (p q : List α) :
    ReflTransGen (Step R) (p ++ u ++ q) (p ++ v ++ q) :=
  ReflTransGen.lift (fun w => p ++ w ++ q) (fun _ _ (hs : Step R _ _) => hs.append p q) _ _ h

theorem join_step_append {u v : List α} (h : Join (ReflTransGen (Step R)) u v) (p q : List α) :
    Join (ReflTransGen (Step R)) (p ++ u ++ q) (p ++ v ++ q) := by
  obtain ⟨w, hu, hv⟩ := h
  exact ⟨p ++ w ++ q, reflTransGen_step_append hu p q, reflTransGen_step_append hv p q⟩

theorem eqvGen_step_append {u v : List α} (h : EqvGen (Step R) u v) (p q : List α) :
    EqvGen (Step R) (p ++ u ++ q) (p ++ v ++ q) := by
  induction h with
  | rel _ _ h => exact .rel _ _ (h.append p q)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-! ### Critical pairs -/

/-- **Critical pairs of a string rewriting system.** For a set `R` of rules, a critical pair is
the pair of words to which a word made of two overlapping left sides rewrites in its two ways.
Either a nonempty word `a` is a suffix of a left side `x a` and a prefix of a left side `a y`,
with rules `(x a, r₁)` and `(a y, r₂)`, and the pair is `(r₁ y, x r₂)`; or a left side `l` of a
rule `(l, r₂)` occurs in the left side of a rule `(x l y, r₁)`, and the pair is
`(r₁, x r₂ y)`.

Source: R. V. Book and F. Otto, *String-Rewriting Systems*, Springer, 1993, §2.3 "Testing for
Local Confluence", pp. 50–52, which takes both kinds.

Source: S. Bhatia, A. Egri-Nagy, S. Serdoz, C. E. Praeger, V. Gebhardt and A. Francis, "A
path-deformation framework for determining weighted genome rearrangement distance",
arXiv:2008.05560 (2020), Definition 5.5, which takes only
the first kind. -/
inductive CriticalPair (R : Set (List α × List α)) : List α → List α → Prop
  | overlap {x a y r₁ r₂ : List α} : (x ++ a, r₁) ∈ R → (a ++ y, r₂) ∈ R → a ≠ [] →
      CriticalPair R (r₁ ++ y) (x ++ r₂)
  | inclusion {x l y r₁ r₂ : List α} : (x ++ l ++ y, r₁) ∈ R → (l, r₂) ∈ R →
      CriticalPair R r₁ (x ++ r₂ ++ y)

-- The two words of a critical pair are one-step reducts of one word.
theorem CriticalPair.exists_source {p q : List α} (h : CriticalPair R p q) :
    ∃ w, Step R w p ∧ Step R w q := by
  cases h with
  | @overlap x a y r₁ r₂ h₁ h₂ _ =>
    refine ⟨x ++ a ++ y, ?_, ?_⟩
    · simpa using Step.mk (R := R) [] y h₁
    · simpa [List.append_assoc] using Step.mk (R := R) x [] h₂
  | @inclusion x l y r₁ r₂ h₁ h₂ =>
    exact ⟨x ++ l ++ y, by simpa using Step.mk (R := R) [] [] h₁, Step.mk x y h₂⟩

-- A peak `x₁ l₁ y₁ = x₁ m l₂ y₂` whose first rewrite starts no later than the second joins,
-- given that the critical pairs join.
theorem join_of_peak {x₁ l₁ y₁ r₁ l₂ y₂ r₂ m : List α} (h₁ : (l₁, r₁) ∈ R)
    (h₂ : (l₂, r₂) ∈ R) (hcp : ∀ p q, CriticalPair R p q → Join (ReflTransGen (Step R)) p q)
    (h : l₁ ++ y₁ = m ++ (l₂ ++ y₂)) :
    Join (ReflTransGen (Step R)) (x₁ ++ r₁ ++ y₁) (x₁ ++ m ++ r₂ ++ y₂) := by
  rcases List.append_eq_append_iff.1 h with ⟨m', rfl, rfl⟩ | ⟨k, rfl, hk⟩
  · -- The two left sides are disjoint.
    refine ⟨x₁ ++ r₁ ++ m' ++ r₂ ++ y₂, .single ?_, .single ?_⟩
    · simpa [List.append_assoc] using Step.mk (R := R) (x₁ ++ r₁ ++ m') y₂ h₂
    · simpa [List.append_assoc] using Step.mk (R := R) x₁ (m' ++ r₂ ++ y₂) h₁
  · rcases List.append_eq_append_iff.1 hk with ⟨k', rfl, rfl⟩ | ⟨z, rfl, rfl⟩
    · -- The second left side lies inside the first.
      have h₁' : (m ++ l₂ ++ k', r₁) ∈ R := by simpa [List.append_assoc] using h₁
      simpa [List.append_assoc] using join_step_append (hcp _ _ (.inclusion h₁' h₂)) x₁ y₁
    · by_cases hk0 : k = []
      · -- The two left sides are adjacent.
        subst hk0
        simp only [List.append_nil, List.nil_append] at h₁ h₂
        refine ⟨x₁ ++ r₁ ++ r₂ ++ y₂, .single ?_, .single ?_⟩
        · simpa [List.append_assoc] using Step.mk (R := R) (x₁ ++ r₁) y₂ h₂
        · simpa [List.append_assoc] using Step.mk (R := R) x₁ (r₂ ++ y₂) h₁
      · -- A nonempty suffix of the first left side is a prefix of the second.
        simpa [List.append_assoc] using join_step_append (hcp _ _ (.overlap h₁ h₂ hk0)) x₁ y₂

-- If every critical pair joins, the system is locally confluent.
theorem locallyConfluent_of_criticalPair_join
    (hcp : ∀ p q, CriticalPair R p q → Join (ReflTransGen (Step R)) p q) :
    LocallyConfluent (Step R) := by
  intro w v₁ v₂ hv₁ hv₂
  obtain ⟨x₁, l₁, r₁, y₁, h₁, rfl, rfl⟩ := step_iff.1 hv₁
  obtain ⟨x₂, l₂, r₂, y₂, h₂, hw, rfl⟩ := step_iff.1 hv₂
  have hw' : x₁ ++ (l₁ ++ y₁) = x₂ ++ (l₂ ++ y₂) := by simpa [List.append_assoc] using hw
  rcases List.append_eq_append_iff.1 hw' with ⟨m, rfl, hm⟩ | ⟨m, rfl, hm⟩
  · exact join_of_peak h₁ h₂ hcp hm
  · obtain ⟨c, hc₁, hc₂⟩ := join_of_peak (x₁ := x₂) h₂ h₁ hcp hm
    exact ⟨c, hc₂, hc₁⟩

-- The critical-pair lemma: a terminating string rewriting system is confluent if and only if
-- the two words of each critical pair have a common reduct.
theorem confluent_iff_criticalPair_join (ht : Terminating (Step R)) :
    Confluent (Step R) ↔ ∀ p q, CriticalPair R p q → Join (ReflTransGen (Step R)) p q := by
  constructor
  · intro hc p q hpq
    obtain ⟨w, hp, hq⟩ := hpq.exists_source
    exact hc (.single hp) (.single hq)
  · intro hcp
    exact LocallyConfluent.terminating_toConfluent (locallyConfluent_of_criticalPair_join hcp) ht

/-! ### The weighted lexicographic order -/

/-- **Weighted lexicographic order on words over an alphabet.** For weights
`ω : α → ℝ` and a relation `r` on letters, with `r a b` read as `a ≻ b`, a word `u` is greater
than a word `v` when the total weight `Σ ω` of `u` is larger, or when the two total weights are
equal and `u = x a u'`, `v = x b v'` for a common prefix `x` and letters `a` and `b` with `r a b`.

Source: S. Bhatia, A. Egri-Nagy, S. Serdoz, C. E. Praeger, V. Gebhardt and A. Francis, "A
path-deformation framework for determining weighted genome rearrangement distance",
arXiv:2008.05560 (2020), Definition 5.3, for a nonempty
finite set of letters with positive weights and an ordering of the letters. -/
def WeightedLexGT (ω : α → ℝ) (r : α → α → Prop) (u v : List α) : Prop :=
  (v.map ω).sum < (u.map ω).sum ∨
    ((u.map ω).sum = (v.map ω).sum ∧
      ∃ x u' v' a b, u = x ++ a :: u' ∧ v = x ++ b :: v' ∧ r a b)

variable {ω : α → ℝ} {r : α → α → Prop}

theorem lexTie_irrefl [Std.Irrefl r] {u : List α} :
    ¬ ∃ x u' v' a b, u = x ++ a :: u' ∧ u = x ++ b :: v' ∧ r a b := by
  rintro ⟨x, u', v', a, b, h₁, h₂, hab⟩
  rw [h₁] at h₂
  obtain ⟨rfl, -⟩ := List.cons_eq_cons.1 (List.append_cancel_left h₂)
  exact irrefl_of r a hab

theorem lexTie_trans [IsTrans α r] {u v w : List α}
    (h₁ : ∃ x u' v' a b, u = x ++ a :: u' ∧ v = x ++ b :: v' ∧ r a b)
    (h₂ : ∃ x u' v' a b, v = x ++ a :: u' ∧ w = x ++ b :: v' ∧ r a b) :
    ∃ x u' v' a b, u = x ++ a :: u' ∧ w = x ++ b :: v' ∧ r a b := by
  obtain ⟨x, u', v', a, b, rfl, rfl, hab⟩ := h₁
  obtain ⟨y, v'', w', c, d, hv, rfl, hcd⟩ := h₂
  rcases List.append_eq_append_iff.1 hv with ⟨m, rfl, hm⟩ | ⟨m, rfl, hm⟩
  · cases m with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 (by simpa using hm)
      exact ⟨x, u', w', a, d, rfl, by simp, trans_of r hab hcd⟩
    | cons m₀ m' =>
      obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 (by simpa using hm)
      exact ⟨x, u', m' ++ d :: w', a, b, rfl, by simp, hab⟩
  · cases m with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 (by simpa using hm)
      exact ⟨y, u', w', a, d, by simp, rfl, trans_of r hab hcd⟩
    | cons m₀ m' =>
      obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 (by simpa using hm)
      exact ⟨y, m' ++ a :: u', w', _, d, by simp, rfl, hcd⟩

-- Two words are equal, one is a proper prefix of the other, or they first differ at a position
-- where their letters are comparable.
theorem eq_or_prefix_or_lexTie [Std.Trichotomous r] (u v : List α) :
    u = v ∨ (∃ z, z ≠ [] ∧ v = u ++ z) ∨ (∃ z, z ≠ [] ∧ u = v ++ z) ∨
      (∃ x u' v' a b, u = x ++ a :: u' ∧ v = x ++ b :: v' ∧ r a b) ∨
      (∃ x u' v' a b, v = x ++ a :: u' ∧ u = x ++ b :: v' ∧ r a b) := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact Or.inl rfl
    | cons b v => exact Or.inr (Or.inl ⟨b :: v, by simp, by simp⟩)
  | cons a u ih =>
    cases v with
    | nil => exact Or.inr (Or.inr (Or.inl ⟨a :: u, by simp, by simp⟩))
    | cons b v =>
      rcases trichotomous_of r a b with hab | rfl | hba
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨[], u, v, a, b, rfl, rfl, hab⟩)))
      · rcases ih v with h | ⟨z, hz, h⟩ | ⟨z, hz, h⟩ | ⟨x, u', v', c, d, h₁, h₂, h⟩ |
            ⟨x, u', v', c, d, h₁, h₂, h⟩
        · exact Or.inl (by rw [h])
        · exact Or.inr (Or.inl ⟨z, hz, by rw [h]; rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨z, hz, by rw [h]; rfl⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            ⟨a :: x, u', v', c, d, by rw [h₁]; rfl, by rw [h₂]; rfl, h⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr
            ⟨a :: x, u', v', c, d, by rw [h₁]; rfl, by rw [h₂]; rfl, h⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨[], v, u, b, a, rfl, rfl, hba⟩)))

-- A word is no lighter than the words below it.
theorem WeightedLexGT.sum_le {u v : List α} (h : WeightedLexGT ω r u v) :
    (v.map ω).sum ≤ (u.map ω).sum := by
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.ge

-- The weighted lexicographic order is a strict total order on words.
theorem weightedLexGT_isStrictTotalOrder (hω : ∀ a, 0 < ω a) [IsStrictTotalOrder α r] :
    IsStrictTotalOrder (List α) (WeightedLexGT ω r) where
  trichotomous u v huv hvu := by
    rcases lt_trichotomy (u.map ω).sum (v.map ω).sum with h | h | h
    · exact absurd (Or.inl h) hvu
    · rcases eq_or_prefix_or_lexTie (r := r) u v with h' | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | h' | h'
      · exact h'
      · have := List.sum_pos (z.map ω) (by simpa using fun a _ => hω a) (by simpa using hz)
        simp only [List.map_append, List.sum_append] at h
        linarith
      · have := List.sum_pos (z.map ω) (by simpa using fun a _ => hω a) (by simpa using hz)
        simp only [List.map_append, List.sum_append] at h
        linarith
      · exact absurd (Or.inr ⟨h, h'⟩) huv
      · exact absurd (Or.inr ⟨h.symm, h'⟩) hvu
    · exact absurd (Or.inl h) huv
  irrefl u h := by
    rcases h with h | ⟨-, h⟩
    · exact lt_irrefl _ h
    · exact lexTie_irrefl h
  trans u v w h₁ h₂ := by
    rcases h₁ with h₁ | ⟨e₁, h₁⟩ <;> rcases h₂ with h₂ | ⟨e₂, h₂⟩
    · exact Or.inl (h₂.trans h₁)
    · exact Or.inl (e₂ ▸ h₁)
    · exact Or.inl (h₂.trans_eq e₁.symm)
    · exact Or.inr ⟨e₁.trans e₂, lexTie_trans h₁ h₂⟩

-- The weighted lexicographic order is compatible with concatenation.
theorem WeightedLexGT.append {u v : List α} (h : WeightedLexGT ω r u v) (p q : List α) :
    WeightedLexGT ω r (p ++ u ++ q) (p ++ v ++ q) := by
  rcases h with h | ⟨e, x, u', v', a, b, rfl, rfl, hab⟩
  · left
    simp only [List.map_append, List.sum_append]
    linarith
  · right
    refine ⟨by simp only [List.map_append, List.sum_append] at e ⊢; linarith,
      p ++ x, u' ++ q, v' ++ q, a, b, by simp, by simp, hab⟩

-- For a finite alphabet with positive weights, only finitely many words have weight at most
-- `B`, since every letter weighs at least the least weight.
theorem finite_setOf_sum_map_le [Finite α] (hω : ∀ a, 0 < ω a) (B : ℝ) :
    {v : List α | (v.map ω).sum ≤ B}.Finite := by
  cases isEmpty_or_nonempty α with
  | inl _ =>
    refine (Set.finite_singleton ([] : List α)).subset fun v _ => ?_
    cases v with
    | nil => rfl
    | cons a _ => exact isEmptyElim a
  | inr _ =>
    obtain ⟨a₀, ha₀⟩ := Finite.exists_min ω
    refine (List.finite_length_le α ⌊B / ω a₀⌋₊).subset fun v hv => ?_
    have hlen : (v.length : ℝ) * ω a₀ ≤ (v.map ω).sum := by
      have := List.length_nsmul_le_sum (v.map ω) (ω a₀) (by simpa using fun b _ => ha₀ b)
      simpa [nsmul_eq_mul] using this
    have hle : (v.length : ℝ) ≤ B / ω a₀ := by
      rw [le_div_iff₀ (hω a₀)]
      exact hlen.trans hv
    exact Nat.le_floor hle

-- The weighted lexicographic order is well-founded: no infinite strictly decreasing chain.
theorem weightedLexGT_wellFounded [Finite α] (hω : ∀ a, 0 < ω a) [IsStrictTotalOrder α r] :
    WellFounded (Function.swap (WeightedLexGT ω r)) := by
  have := weightedLexGT_isStrictTotalOrder hω (r := r)
  refine ⟨fun u => ?_⟩
  have hwf : Set.WellFoundedOn {v : List α | (v.map ω).sum ≤ (u.map ω).sum}
      (Function.swap (WeightedLexGT ω r)) :=
    (finite_setOf_sum_map_le hω _).wellFoundedOn
  suffices h : ∀ v : {v : List α | (v.map ω).sum ≤ (u.map ω).sum},
      Acc (Function.swap (WeightedLexGT ω r)) v.1 from
    h ⟨u, show (u.map ω).sum ≤ (u.map ω).sum from le_rfl⟩
  intro v
  induction v using WellFounded.induction hwf with
  | _ v ih =>
    refine Acc.intro _ fun y hy => ?_
    have hv : (v.1.map ω).sum ≤ (u.map ω).sum := v.2
    exact ih ⟨y, show (y.map ω).sum ≤ (u.map ω).sum from (WeightedLexGT.sum_le hy).trans hv⟩ hy

-- Each rewriting step of a system whose rules decrease is a decrease.
theorem WeightedLexGT.of_step (hR : ∀ l r', (l, r') ∈ R → WeightedLexGT ω r l r')
    {u v : List α} (h : Step R u v) : WeightedLexGT ω r u v := by
  obtain ⟨x, y, hl⟩ := h
  exact (hR _ _ hl).append x y

-- A rewriting system whose rules decrease in the weighted lexicographic order terminates.
theorem terminating_of_forall_weightedLexGT [Finite α] (hω : ∀ a, 0 < ω a)
    [IsStrictTotalOrder α r] (hR : ∀ l r', (l, r') ∈ R → WeightedLexGT ω r l r') :
    Terminating (Step R) :=
  Subrelation.wf (fun h => WeightedLexGT.of_step hR h) (weightedLexGT_wellFounded hω)

-- A reduction is no increase: the reduct is the word itself or below it.
theorem WeightedLexGT.of_reflTransGen [IsStrictTotalOrder α r]
    (hR : ∀ l r', (l, r') ∈ R → WeightedLexGT ω r l r') (hω : ∀ a, 0 < ω a) {u v : List α}
    (h : ReflTransGen (Step R) u v) : v = u ∨ WeightedLexGT ω r u v := by
  have := weightedLexGT_isStrictTotalOrder hω (r := r)
  rcases reflTransGen_iff_eq_or_transGen.1 h with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    have h' : TransGen (WeightedLexGT ω r) u v :=
      TransGen.lift id (fun _ _ (hs : Step R _ _) => WeightedLexGT.of_step hR hs) _ _ h
    rwa [transGen_eq_self] at h'

/-! ### Knuth–Bendix completion -/

-- The rules `(u, v)` with `gt u v` such that `(u, v)` or `(v, u)` is a relation of `E`.
def orient (gt : List α → List α → Prop) (E : Set (List α × List α)) :
    Set (List α × List α) :=
  {p | (p ∈ E ∨ p.swap ∈ E) ∧ gt p.1 p.2}

/-- **A step of Knuth–Bendix completion of a string rewriting system.** For a relation `gt` on
words, a set `R` of rules takes a step to `R ∪ {(s, t)}` when some critical pair `(p, q)` of `R`
has no common reduct, `s` and `t` are reducts of `p` and `q`, in either order, by zero or more
steps of `R`, and `gt s t`.

Source: S. Bhatia, A. Egri-Nagy, S. Serdoz, C. E. Praeger, V. Gebhardt and A. Francis, "A
path-deformation framework for determining weighted genome rearrangement distance",
arXiv:2008.05560 (2020), Section 5.2, which resolves a
critical pair `(u, v)` by the rule `u → v` if `u > v` and `v → u` otherwise.

Source: R. V. Book and F. Otto, *String-Rewriting Systems*, Springer, 1993, §2.4 "The
Knuth–Bendix Completion Procedure", pp. 52–57. -/
inductive KnuthBendixStep (gt : List α → List α → Prop) (R : Set (List α × List α)) :
    Set (List α × List α) → Prop
  | mk {p q s t : List α} : CriticalPair R p q → ¬ Join (ReflTransGen (Step R)) p q →
      (ReflTransGen (Step R) p s ∧ ReflTransGen (Step R) q t ∨
        ReflTransGen (Step R) p t ∧ ReflTransGen (Step R) q s) →
      gt s t → KnuthBendixStep gt R (insert (s, t) R)

-- Orienting the relations of `E` keeps their Thue congruence.
theorem eqvGen_step_orient_iff (hω : ∀ a, 0 < ω a) [IsStrictTotalOrder α r]
    (E : Set (List α × List α)) {u v : List α} :
    EqvGen (Step (orient (WeightedLexGT ω r) E)) u v ↔ EqvGen (Step E) u v := by
  have := weightedLexGT_isStrictTotalOrder hω (r := r)
  constructor
  · refine EqvGen.eqvGen_le (r' := EqvGen (Step E)) (fun a b h => ?_) u v
    obtain ⟨x, y, ⟨hE | hE, -⟩⟩ := h
    · exact .rel _ _ (.mk x y hE)
    · exact .symm _ _ (.rel _ _ (.mk x y hE))
  · refine EqvGen.eqvGen_le (r' := EqvGen (Step (orient (WeightedLexGT ω r) E)))
      (fun a b h => ?_) u v
    obtain ⟨x, y, hE⟩ := h
    rename_i l r'
    rcases trichotomous_of (WeightedLexGT ω r) l r' with hlr | rfl | hrl
    · exact .rel _ _ (.mk x y ⟨Or.inl hE, hlr⟩)
    · exact .refl _
    · exact .symm _ _ (.rel _ _ (.mk x y ⟨Or.inr hE, hrl⟩))

-- A Knuth–Bendix step keeps the Thue congruence.
theorem KnuthBendixStep.eqvGen_iff {gt : List α → List α → Prop} {R' : Set (List α × List α)}
    (h : KnuthBendixStep gt R R') {u v : List α} :
    EqvGen (Step R') u v ↔ EqvGen (Step R) u v := by
  obtain ⟨hcp, -, hred, -⟩ := h
  rename_i p q s t
  have hst : EqvGen (Step R) s t := by
    obtain ⟨w, hwp, hwq⟩ := hcp.exists_source
    have hpq : EqvGen (Step R) p q := .trans _ _ _ (.symm _ _ (.rel _ _ hwp)) (.rel _ _ hwq)
    rcases hred with ⟨hps, hqt⟩ | ⟨hpt, hqs⟩
    · exact .trans _ _ _ (.symm _ _ hps.to_eqvGen) (.trans _ _ _ hpq hqt.to_eqvGen)
    · exact .trans _ _ _ (.symm _ _ hqs.to_eqvGen) (.trans _ _ _ (.symm _ _ hpq) hpt.to_eqvGen)
  constructor
  · refine EqvGen.eqvGen_le (r' := EqvGen (Step R)) (fun a b hab => ?_) u v
    obtain ⟨x, y, hmem⟩ := hab
    rcases Set.mem_insert_iff.1 hmem with heq | hmem
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact eqvGen_step_append hst x y
    · exact .rel _ _ (.mk x y hmem)
  · exact EqvGen.mono (fun a b hab => hab.mono (Set.subset_insert _ _)) u v

-- When no Knuth–Bendix step applies, every critical pair has a common reduct.
theorem criticalPair_join_of_forall_not_knuthBendixStep [IsStrictTotalOrder α r]
    (hω : ∀ a, 0 < ω a) (hstop : ∀ R', ¬ KnuthBendixStep (WeightedLexGT ω r) R R') :
    ∀ p q, CriticalPair R p q → Join (ReflTransGen (Step R)) p q := by
  have := weightedLexGT_isStrictTotalOrder hω (r := r)
  intro p q hpq
  by_contra hj
  rcases trichotomous_of (WeightedLexGT ω r) p q with hlt | rfl | hgt
  · exact hstop _ (.mk hpq hj (Or.inl ⟨.refl, .refl⟩) hlt)
  · exact hj ⟨p, .refl, .refl⟩
  · exact hstop _ (.mk hpq hj (Or.inr ⟨.refl, .refl⟩) hgt)

-- Along a run of Knuth–Bendix completion from the oriented relations of a finite set `E`, the
-- system stays finite, its rules decrease, and its Thue congruence is that of `E`.
theorem knuthBendix_invariant (hω : ∀ a, 0 < ω a) [IsStrictTotalOrder α r]
    {E : Set (List α × List α)} (hE : E.Finite)
    (hrun : ReflTransGen (KnuthBendixStep (WeightedLexGT ω r)) (orient (WeightedLexGT ω r) E) R) :
    R.Finite ∧ (∀ l r', (l, r') ∈ R → WeightedLexGT ω r l r') ∧
      ∀ u v, EqvGen (Step R) u v ↔ EqvGen (Step E) u v := by
  induction hrun with
  | refl =>
    refine ⟨(hE.union (hE.image Prod.swap)).subset fun p hp => ?_,
      fun l r' h => h.2, fun u v => eqvGen_step_orient_iff hω E⟩
    rcases hp.1 with hp | hp
    · exact Or.inl hp
    · exact Or.inr ⟨p.swap, hp, Prod.swap_swap p⟩
  | tail _ hstep ih =>
    obtain ⟨hfin, hdec, heq⟩ := ih
    refine ⟨?_, ?_, fun u v => hstep.eqvGen_iff.trans (heq u v)⟩
    · obtain ⟨-, -, -, -⟩ := hstep
      exact hfin.insert _
    · obtain ⟨-, -, -, hgt⟩ := hstep
      intro l r' h
      rcases Set.mem_insert_iff.1 h with heq' | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq'
        exact hgt
      · exact hdec l r' h

-- If Knuth–Bendix completion, started from the oriented relations of a finite set `E`, stops,
-- it yields a finite, terminating, confluent system whose rules decrease and whose Thue
-- congruence is that of `E`.
theorem knuthBendix_complete [Finite α] (hω : ∀ a, 0 < ω a) [IsStrictTotalOrder α r]
    {E : Set (List α × List α)} (hE : E.Finite)
    (hrun : ReflTransGen (KnuthBendixStep (WeightedLexGT ω r)) (orient (WeightedLexGT ω r) E) R)
    (hstop : ∀ R', ¬ KnuthBendixStep (WeightedLexGT ω r) R R') :
    R.Finite ∧ (∀ l r', (l, r') ∈ R → WeightedLexGT ω r l r') ∧ Terminating (Step R) ∧
      Confluent (Step R) ∧ ∀ u v, EqvGen (Step R) u v ↔ EqvGen (Step E) u v := by
  obtain ⟨hfin, hdec, heq⟩ := knuthBendix_invariant hω hE hrun
  have ht := terminating_of_forall_weightedLexGT hω hdec
  exact ⟨hfin, hdec, ht, (confluent_iff_criticalPair_join ht).2
    (criticalPair_join_of_forall_not_knuthBendixStep hω hstop), heq⟩

/-! ### Normal forms are least -/

-- In a terminating, confluent system whose rules decrease, the words with a given value of an
-- invariant `Γ` that classifies the Thue congruence all reduce to one irreducible word, the least
-- such word in the weighted lexicographic order and the lightest.
theorem exists_normalForm_isLeast {β : Type*} [IsStrictTotalOrder α r] (hω : ∀ a, 0 < ω a)
    (hR : ∀ l r', (l, r') ∈ R → WeightedLexGT ω r l r') (ht : Terminating (Step R))
    (hc : Confluent (Step R)) (Γ : List α → β)
    (hΓ : ∀ u v, EqvGen (Step R) u v ↔ Γ u = Γ v) (w : List α) :
    ∃ nf, Γ nf = Γ w ∧ Normal (Step R) nf ∧
      (∀ u, Γ u = Γ w → ReflTransGen (Step R) u nf) ∧
      (∀ u, Γ u = Γ w → u ≠ nf → WeightedLexGT ω r u nf) ∧
      IsLeast {x | ∃ u, Γ u = Γ w ∧ (u.map ω).sum = x} (nf.map ω).sum := by
  obtain ⟨nf, hwnf, hnf⟩ := ht.to_normalizing w
  have hN : Cslib.Semantics.Rewriting.NormalForm (Step R) w nf := ⟨hwnf, hnf⟩
  have hred : ∀ u, Γ u = Γ w → ReflTransGen (Step R) u nf := fun u hu =>
    (hN.of_convertible hc ((hΓ u w).2 hu)).reduces
  have hgt : ∀ u, Γ u = Γ w → u ≠ nf → WeightedLexGT ω r u nf := fun u hu hne =>
    ((WeightedLexGT.of_reflTransGen hR hω (hred u hu)).resolve_left (Ne.symm hne))
  refine ⟨nf, ((hΓ w nf).1 hN.convertible).symm, hnf, hred, hgt, ⟨⟨nf, ?_, rfl⟩, ?_⟩⟩
  · exact ((hΓ w nf).1 hN.convertible).symm
  · rintro x ⟨u, hu, rfl⟩
    by_cases hne : u = nf
    · rw [hne]
    · exact (hgt u hu hne).sum_le

end Cslib.StringRewriting
