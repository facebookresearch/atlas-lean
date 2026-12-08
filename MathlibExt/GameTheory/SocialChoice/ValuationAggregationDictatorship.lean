/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SocialChoice.ValuationAggregation
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Set.Subsingleton
import Mathlib.Algebra.Order.IsBotOne
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.Fin.Basic

/-!
# Dictatorship theorems for valuation aggregation

Three theorems of Pauly and van Hees on aggregating the individuals' valuations of a
propositional agenda into a collective valuation, in Post's many-valued logic, where negation adds
`1` modulo `t` and conjunction takes the minimum.

## Main results

* `not_anonymous_and_systematic`: in two-valued logic, with at least two individuals and an agenda
  containing `p`, `q`, `p ∧ q` and `¬(p ∧ q)` for two distinct atoms, no aggregation function is
  both anonymous and systematic (the List–Pettit theorem in valuation form).
* `responsive_and_independent_iff_dictatorship`: for an atomically closed agenda with at least
  two atoms and `t ≥ 2`, an aggregation function is responsive and independent of irrelevant
  alternatives if and only if it is a dictatorship.
* `weaklyResponsive_and_independent_iff_dictatorship`: the same in two-valued logic with weak
  responsiveness in place of responsiveness.

## Implementation notes

The value of the literal `¬ᵏ p` under a valuation `v` is `v p + k` in `Fin t`, so the collective
value of a literal is determined by the collective value of its atom. Independence then lets every
proposition of the agenda be decided from the individuals' values of that proposition alone, and
the conjunction of two literals on different atoms gives the source's Lemma 2: the minimum of the
collective values of the two literals is a function of the individuals' minima (here in the form
`min_aggregate_eq`). Responsiveness, or weak responsiveness in two-valued logic, enters only
through the source's Lemma 3: a literal that every individual values `0` gets the collective value
`0` (`aggregate_eq_zero_of_responsive`, `aggregate_eq_zero_of_weaklyResponsive`). The diagonal
induction of the source's proof of Theorem 2 is `dictatorship_of_aggregate_eq_zero`: if every
individual `i` had a profile and an atom `pᵢ` of the agenda on which the collective value differs
from `i`'s, then for every `k ≤ n` there would be two literals on different atoms and profiles in
which the individuals `0, …, k - 1` value them `0` and the collective values them otherwise,
which fails at `k = n`.

The List–Pettit theorem is proved here from the identities the decision method of a systematic
rule satisfies (it commutes with minima and with negation, and anonymity makes it symmetric), not
by the profile of the source's appendix, which Pauly and van Hees cite but do not prove.

## References

* M. Pauly and M. van Hees, *Logical Constraints on Judgement Aggregation*, Journal of
  Philosophical Logic 35(6) (2006), 569–585, Sections 3 and 4, Theorems 1–3 and Lemmas 1–3.
* C. List and P. Pettit, *Aggregating Sets of Judgments: An Impossibility Result*, Economics and
  Philosophy 18 (2002), 89–110.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace MathlibExt.GameTheory.PostLogic

open Fin.NatCast

variable {Atom : Type u} {n t : ℕ}

/-! ### Values of literals and conjunctions -/

section Values

variable [NeZero t] (ht : 2 ≤ t)

-- Negation adds `1` in `Fin t`.
theorem evaluate_neg (v : Valuation Atom t) (φ : Formula Atom) :
    evaluate ht v (.neg φ) = evaluate ht v φ + 1 := by
  ext
  simp only [evaluate, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < t)]

-- The value of `¬ᵏ p` is the value of `p` plus `k` in `Fin t`.
theorem evaluate_literal (v : Valuation Atom t) (p : Atom) :
    ∀ k : ℕ, evaluate ht v (literal p k) = v p + (k : Fin t)
  | 0 => by simp [literal, evaluate]
  | k + 1 => by
      rw [literal, evaluate_neg, evaluate_literal v p k, Nat.cast_succ, add_assoc]

-- Valuations that agree on the atoms of a formula agree on the formula.
theorem evaluate_congr {v w : Valuation Atom t} :
    ∀ φ : Formula Atom, (∀ p ∈ atoms φ, v p = w p) → evaluate ht v φ = evaluate ht w φ
  | .atom p, h => h p rfl
  | .neg φ, h => by
      rw [evaluate_neg, evaluate_neg, evaluate_congr φ h]
  | .conj φ ψ, h => by
      simp only [evaluate]
      rw [evaluate_congr φ fun p hp => h p (Or.inl hp),
        evaluate_congr ψ fun p hp => h p (Or.inr hp)]

end Values

/-! ### Profiles -/

-- The profile in which individual `i` gives the atom `p` the value `x i` and every other atom
-- the value `y i`.
private noncomputable def pairProfile (p : Atom) (x y : Fin n → Fin t) : Profile Atom n t := by
  classical exact fun i r => if r = p then x i else y i

private theorem pairProfile_left (p : Atom) (x y : Fin n → Fin t) (i : Fin n) :
    pairProfile p x y i p = x i := by
  classical simp [pairProfile]

private theorem pairProfile_right {p r : Atom} (h : r ≠ p) (x y : Fin n → Fin t) (i : Fin n) :
    pairProfile p x y i r = y i := by
  classical simp [pairProfile, h]

/-! ### Independence and conjunctions of literals -/

section Independence

variable [NeZero t] {hn : 1 ≤ n} {ht : 2 ≤ t} {Y : Agenda Atom}
  {A : Profile Atom n t → Valuation Atom t}

-- Under independence, the collective value of a literal of the agenda depends only on the
-- individuals' values of its atom.
theorem aggregate_literal_congr
    (hind : (valuationAggregationPredicates n t hn ht Y A).1.independent) {p : Atom} {k : ℕ}
    (hl : literal p k ∈ Y.val) {v w : Profile Atom n t} (h : ∀ i, v i p = w i p) :
    evaluate ht (A v) (literal p k) = evaluate ht (A w) (literal p k) :=
  (valuationAggregationPredicates n t hn ht Y A).2.2.1.mp hind _ hl v w fun i => by
    rw [evaluate_literal, evaluate_literal, h i]

-- The source's Lemma 2 for two literals on different atoms: if the individuals' minima of the two
-- literals agree in two pairs of profiles, so do the minima of their collective values.
theorem min_aggregate_eq
    (hind : (valuationAggregationPredicates n t hn ht Y A).1.independent) {p q : Atom}
    (hpq : p ≠ q) {k m : ℕ}
    (hp : literal p k ∈ Y.val) (hq : literal q m ∈ Y.val)
    (hpqY : Formula.conj (literal p k) (literal q m) ∈ Y.val) {v₁ w₁ v₂ w₂ : Profile Atom n t}
    (h : ∀ i, min (evaluate ht (v₁ i) (literal p k)) (evaluate ht (w₁ i) (literal q m)) =
      min (evaluate ht (v₂ i) (literal p k)) (evaluate ht (w₂ i) (literal q m))) :
    min (evaluate ht (A v₁) (literal p k)) (evaluate ht (A w₁) (literal q m)) =
      min (evaluate ht (A v₂) (literal p k)) (evaluate ht (A w₂) (literal q m)) := by
  -- Profiles taking the `p`-values of `v₁`, `v₂` and the `q`-values of `w₁`, `w₂`.
  have hpair : ∀ v w : Profile Atom n t, ∃ u : Profile Atom n t,
      (∀ i, u i p = v i p) ∧ ∀ i, u i q = w i q := fun v w =>
    ⟨pairProfile p (fun i => v i p) (fun i => w i q), fun i => pairProfile_left _ _ _ i,
      fun i => pairProfile_right hpq.symm _ _ i⟩
  obtain ⟨u₁, h₁p, h₁q⟩ := hpair v₁ w₁
  obtain ⟨u₂, h₂p, h₂q⟩ := hpair v₂ w₂
  have lit : ∀ (u v : Profile Atom n t) (r : Atom) (j : ℕ), (∀ i, u i r = v i r) →
      ∀ i, evaluate ht (u i) (literal r j) = evaluate ht (v i) (literal r j) :=
    fun u v r j h i => by rw [evaluate_literal, evaluate_literal, h i]
  -- Independence on the conjunction.
  have hind' := (valuationAggregationPredicates n t hn ht Y A).2.2.1.mp hind
  have hc := hind' _ hpqY u₁ u₂ fun i => by
    simp only [evaluate]
    rw [lit u₁ v₁ p k h₁p, lit u₁ w₁ q m h₁q, lit u₂ v₂ p k h₂p, lit u₂ w₂ q m h₂q, h i]
  simp only [evaluate] at hc
  -- Independence on each literal.
  rwa [aggregate_literal_congr hind hp h₁p, aggregate_literal_congr hind hq h₁q,
    aggregate_literal_congr hind hp h₂p, aggregate_literal_congr hind hq h₂q] at hc

-- Some profile gives the literals `¬ᵏ p` and `¬ᵐ q`, on different atoms, any prescribed values.
private theorem exists_profile_literals {p q : Atom} (hpq : p ≠ q) (k m : ℕ) (a b : Fin n → Fin t) :
    ∃ u : Profile Atom n t, ∀ i, evaluate ht (u i) (literal p k) = a i ∧
      evaluate ht (u i) (literal q m) = b i :=
  ⟨pairProfile p (fun i => a i - k) (fun i => b i - m), fun i => by
    rw [evaluate_literal, evaluate_literal, pairProfile_left, pairProfile_right hpq.symm]
    exact ⟨sub_add_cancel _ _, sub_add_cancel _ _⟩⟩

-- The source's Lemmas 2 and 3 together: from profiles in which two literals on different atoms
-- get nonzero collective values, one profile gives each individual the minimum of the two
-- values at both literals, and nonzero collective values at both.
private theorem exists_profile_min
    (hind : (valuationAggregationPredicates n t hn ht Y A).1.independent) {p q : Atom}
    (hpq : p ≠ q) {k m : ℕ}
    (hp : literal p k ∈ Y.val) (hq : literal q m ∈ Y.val)
    (hpqY : Formula.conj (literal p k) (literal q m) ∈ Y.val) {v w : Profile Atom n t}
    (hv : evaluate ht (A v) (literal p k) ≠ 0) (hw : evaluate ht (A w) (literal q m) ≠ 0) :
    ∃ u : Profile Atom n t,
      (∀ i, evaluate ht (u i) (literal p k) =
          min (evaluate ht (v i) (literal p k)) (evaluate ht (w i) (literal q m)) ∧
        evaluate ht (u i) (literal q m) =
          min (evaluate ht (v i) (literal p k)) (evaluate ht (w i) (literal q m))) ∧
      evaluate ht (A u) (literal p k) ≠ 0 ∧ evaluate ht (A u) (literal q m) ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_profile_literals (ht := ht) hpq k m
    (fun i => min (evaluate ht (v i) (literal p k)) (evaluate ht (w i) (literal q m)))
    (fun i => min (evaluate ht (v i) (literal p k)) (evaluate ht (w i) (literal q m)))
  refine ⟨u, hu, ?_⟩
  have h := min_aggregate_eq hind hpq hp hq hpqY (v₁ := v) (w₁ := w) (v₂ := u) (w₂ := u)
    fun i => by rw [(hu i).1, (hu i).2, min_self]
  have hne : min (evaluate ht (A v) (literal p k)) (evaluate ht (A w) (literal q m)) ≠ 0 :=
    fun h0 => (min_eq_zero.mp h0).elim hv hw
  rw [h] at hne
  exact not_or.mp (fun h' => hne (min_eq_zero.mpr h'))

-- If a literal `¬ʲ s` of the agenda takes the collective values `0` and nonzero, every literal
-- `¬ᵏ r` of the agenda on another atom that every individual values `0` gets the collective
-- value `0`.
private theorem aggregate_eq_zero_of_witnesses
    (hind : (valuationAggregationPredicates n t hn ht Y A).1.independent) {r s : Atom}
    (hrs : r ≠ s)
    {k j : ℕ} (hr : literal r k ∈ Y.val) (hs : literal s j ∈ Y.val)
    (hrsY : Formula.conj (literal r k) (literal s j) ∈ Y.val) {w₀ w₁ : Profile Atom n t}
    (h₀ : evaluate ht (A w₀) (literal s j) = 0) (h₁ : evaluate ht (A w₁) (literal s j) ≠ 0)
    {v : Profile Atom n t} (hv : ∀ i, evaluate ht (v i) (literal r k) = 0) :
    evaluate ht (A v) (literal r k) = 0 := by
  by_contra hne
  have h := min_aggregate_eq hind hrs hr hs hrsY (v₁ := v) (w₁ := w₀) (v₂ := v) (w₂ := w₁)
    fun i => by rw [hv i, min_eq_zero.mpr (Or.inl rfl), min_eq_zero.mpr (Or.inl rfl)]
  rw [h₀, min_eq_zero.mpr (Or.inr rfl)] at h
  exact (min_eq_zero.mp h.symm).elim hne h₁

end Independence

/-! ### The diagonal argument -/

section Dictatorship

variable [NeZero t] {hn : 1 ≤ n} {ht : 2 ≤ t} {Y : Agenda Atom}
  {A : Profile Atom n t → Valuation Atom t}

-- The source's proof of Theorem 2, from Lemma 3: for an atomically closed agenda with two
-- atoms, an independent aggregation function under which every literal of the agenda that every
-- individual values `0` gets the collective value `0` is a dictatorship.
theorem dictatorship_of_aggregate_eq_zero
    (hcl : (valuationAggregationPredicates n t hn ht Y A).1.atomicallyClosed)
    (hnt : (atomicAgenda Y).Nontrivial)
    (hind : (valuationAggregationPredicates n t hn ht Y A).1.independent)
    (hzero : ∀ (r : Atom) (k : ℕ), literal r k ∈ Y.val → ∀ v : Profile Atom n t,
      (∀ i, evaluate ht (v i) (literal r k) = 0) → evaluate ht (A v) (literal r k) = 0) :
    ∃ i : Fin n, ∀ v : Profile Atom n t, ∀ φ ∈ Y.val,
      evaluate ht (A v) φ = evaluate ht (v i) φ := by
  obtain ⟨hcl₁, hcl₂, hcl₃⟩ := (valuationAggregationPredicates n t hn ht Y A).2.1.mp hcl
  by_contra hnd
  push Not at hnd
  -- For every individual, an atom of the agenda and a profile where the collective value of the
  -- atom differs from the individual's.
  have hwit : ∀ i : Fin n, ∃ (p : Atom) (V : Profile Atom n t), p ∈ atomicAgenda Y ∧
      A V p ≠ V i p := by
    intro i
    obtain ⟨V, φ, hφ, hne⟩ := hnd i
    by_contra hall
    push Not at hall
    exact hne (evaluate_congr ht φ fun p hp => hall p V (hcl₁ φ hφ p hp))
  choose P V hP hV using hwit
  -- The claim of the diagonal induction.
  have key : ∀ k, k ≤ n → ∃ (r₁ r₂ : Atom) (k₁ k₂ : ℕ) (u₁ u₂ : Profile Atom n t), r₁ ≠ r₂ ∧
      literal r₁ k₁ ∈ Y.val ∧ literal r₂ k₂ ∈ Y.val ∧
      (∀ j : Fin n, j.val < k → evaluate ht (u₁ j) (literal r₁ k₁) = 0) ∧
      (∀ j : Fin n, j.val < k → evaluate ht (u₂ j) (literal r₂ k₂) = 0) ∧
      evaluate ht (A u₁) (literal r₁ k₁) ≠ 0 ∧ evaluate ht (A u₂) (literal r₂ k₂) ≠ 0 := by
    intro k hk
    induction k with
    | zero =>
      -- The literals `¬ p` and `¬ q` for two atoms of the agenda.
      obtain ⟨p, hp, q, hq, hpq⟩ := hnt
      let v₀ : Profile Atom n t := fun _ _ => 0
      have hlit : ∀ r ∈ atomicAgenda Y, literal r 1 ∈ Y.val ∧
          evaluate ht (A v₀) (literal r 1) ≠ 0 := by
        intro r hr
        have h0 := hzero r 0 (hcl₂ r hr 0 (by omega)) v₀ fun i => by
          rw [evaluate_literal, Nat.cast_zero, add_zero]
        rw [evaluate_literal, Nat.cast_zero, add_zero] at h0
        refine ⟨hcl₂ r hr 1 (by omega), ?_⟩
        rw [evaluate_literal, h0, Nat.cast_one, zero_add, Ne, Fin.one_eq_zero_iff]
        omega
      exact ⟨p, q, 1, 1, v₀, v₀, hpq, (hlit p hp).1, (hlit q hq).1,
        fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _),
        (hlit p hp).2, (hlit q hq).2⟩
    | succ k ih =>
      obtain ⟨r₁, r₂, k₁, k₂, u₁, u₂, h12, hl₁, hl₂, hz₁, hz₂, hn₁, hn₂⟩ := ih (by omega)
      let i : Fin n := ⟨k, by omega⟩
      -- One of the two literals is on an atom other than `P i`.
      obtain ⟨r, k', u, hr, hl, hz, hn⟩ : ∃ (r : Atom) (k' : ℕ) (u : Profile Atom n t),
          r ≠ P i ∧ literal r k' ∈ Y.val ∧
          (∀ j : Fin n, j.val < k → evaluate ht (u j) (literal r k') = 0) ∧
          evaluate ht (A u) (literal r k') ≠ 0 := by
        by_cases h : r₁ = P i
        · exact ⟨r₂, k₂, u₂, fun h' => h12 (h.trans h'.symm), hl₂, hz₂, hn₂⟩
        · exact ⟨r₁, k₁, u₁, h, hl₁, hz₁, hn₁⟩
      -- The literal `¬ᵃ (P i)` that individual `i` values `0` in the profile `V i`.
      set a : Fin t := -(V i i (P i)) with ha
      have hla : literal (P i) a.val ∈ Y.val := hcl₂ _ (hP i) _ a.isLt
      have hza : evaluate ht (V i i) (literal (P i) a.val) = 0 := by
        rw [evaluate_literal, Fin.cast_val_eq_self, ha, add_neg_cancel]
      have hna : evaluate ht (A (V i)) (literal (P i) a.val) ≠ 0 := by
        rw [evaluate_literal, Fin.cast_val_eq_self, ha]
        intro h
        exact hV i (eq_of_sub_eq_zero (by rwa [← sub_eq_add_neg] at h))
      obtain ⟨U, hU, hU₁, hU₂⟩ := exists_profile_min hind hr hl hla (hcl₃ _ _ _ _ hl hla) hn hna
      refine ⟨r, P i, k', a.val, U, U, hr, hl, hla, fun j hj => ?_, fun j hj => ?_, hU₁, hU₂⟩
      · rw [(hU j).1, min_eq_zero]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
        · exact Or.inl (hz j hj)
        · exact Or.inr (by rw [show j = i from Fin.ext hj]; exact hza)
      · rw [(hU j).2, min_eq_zero]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
        · exact Or.inl (hz j hj)
        · exact Or.inr (by rw [show j = i from Fin.ext hj]; exact hza)
  obtain ⟨r₁, -, k₁, -, u₁, -, -, hl₁, -, hz₁, -, hn₁, -⟩ := key n le_rfl
  exact hn₁ (hzero r₁ k₁ hl₁ u₁ fun j => hz₁ j j.isLt)

-- The source's Lemma 3: under responsiveness, a literal of an atomically closed agenda that
-- every individual values `0` gets the collective value `0`.
theorem aggregate_eq_zero_of_responsive
    (hcl : (valuationAggregationPredicates n t hn ht Y A).1.atomicallyClosed)
    (hind : (valuationAggregationPredicates n t hn ht Y A).1.independent)
    (hresp : (valuationAggregationPredicates n t hn ht Y A).1.responsive)
    (r : Atom) (k : ℕ) (hr : literal r k ∈ Y.val) (v : Profile Atom n t)
    (hv : ∀ i, evaluate ht (v i) (literal r k) = 0) : evaluate ht (A v) (literal r k) = 0 := by
  obtain ⟨-, -, hcl₃⟩ := (valuationAggregationPredicates n t hn ht Y A).2.1.mp hcl
  obtain ⟨p, q, k₁, m₁, hpq, hp, hq, ⟨w₀, h₀⟩, ⟨w₁, h₁⟩, ⟨w₀', h₀'⟩, ⟨w₁', h₁'⟩⟩ :=
    (valuationAggregationPredicates n t hn ht Y A).2.2.2.1.mp hresp
  by_cases hrp : r = p
  · -- Use the literal on `q`, an atom other than `r`.
    have hrq : r ≠ q := fun h => hpq (hrp.symm.trans h)
    exact aggregate_eq_zero_of_witnesses hind hrq hr hq (hcl₃ _ _ _ _ hr hq)
      (Fin.ext h₀') (fun h => h₁' (by rw [h]; rfl)) hv
  · exact aggregate_eq_zero_of_witnesses hind hrp hr hp (hcl₃ _ _ _ _ hr hp)
      (Fin.ext h₀) (fun h => h₁ (by rw [h]; rfl)) hv

-- The source's Lemma 3 for two-valued logic, from weak responsiveness: a literal of an
-- atomically closed agenda with two atoms that every individual values `0` gets the collective
-- value `0`.
theorem aggregate_eq_zero_of_weaklyResponsive {hn : 1 ≤ n} {ht : 2 ≤ 2} {Y : Agenda Atom}
    {A : Profile Atom n 2 → Valuation Atom 2}
    (hcl : (valuationAggregationPredicates n 2 hn ht Y A).1.atomicallyClosed)
    (hnt : (atomicAgenda Y).Nontrivial)
    (hind : (valuationAggregationPredicates n 2 hn ht Y A).1.independent)
    (hwr : (valuationAggregationPredicates n 2 hn ht Y A).1.weaklyResponsive)
    (r : Atom) (k : ℕ) (hr : literal r k ∈ Y.val) (v : Profile Atom n 2)
    (hv : ∀ i, evaluate ht (v i) (literal r k) = 0) : evaluate ht (A v) (literal r k) = 0 := by
  obtain ⟨hcl₁, hcl₂, hcl₃⟩ := (valuationAggregationPredicates n 2 hn ht Y A).2.1.mp hcl
  -- An atom `p` of the agenda whose collective value takes both values.
  obtain ⟨v₀, v₁, φ, hφ, hne⟩ := (valuationAggregationPredicates n 2 hn ht Y A).2.2.2.2.2.2.1.mp hwr
  obtain ⟨p, hpφ, hp01⟩ : ∃ p ∈ atoms φ, A v₀ p ≠ A v₁ p := by
    by_contra hall
    push Not at hall
    exact hne (evaluate_congr ht φ hall)
  have hp : p ∈ atomicAgenda Y := hcl₁ φ hφ p hpφ
  have hlp : literal p 0 ∈ Y.val := hcl₂ p hp 0 (by omega)
  obtain ⟨w₀, w₁, h₀, h₁⟩ : ∃ w₀ w₁ : Profile Atom n 2, A w₀ p = 0 ∧ A w₁ p = 1 := by
    rcases Fin.exists_fin_two.mp ⟨A v₀ p, rfl⟩ with h | h <;>
      rcases Fin.exists_fin_two.mp ⟨A v₁ p, rfl⟩ with h' | h'
    · exact absurd (h.trans h'.symm) hp01
    · exact ⟨v₀, v₁, h, h'⟩
    · exact ⟨v₁, v₀, h', h⟩
    · exact absurd (h.trans h'.symm) hp01
  by_cases hrp : r = p
  · -- The literal is on `p`: use a literal on another atom `q`.
    subst hrp
    obtain ⟨q, hq, hqr⟩ := hnt.exists_ne r
    by_contra hne
    -- A literal `¬ᶜ q` with a nonzero collective value in the profile `v`.
    obtain ⟨c, hc, hcv⟩ : ∃ c : ℕ, c < 2 ∧ evaluate ht (A v) (literal q c) ≠ 0 := by
      by_cases h : A v q = 0
      · exact ⟨1, by omega, by rw [evaluate_literal, h]; decide⟩
      · exact ⟨0, by omega, by rw [evaluate_literal, Nat.cast_zero, add_zero]; exact h⟩
    -- A profile `z` in which the collective value of `¬ᵏ r` is `0`.
    obtain ⟨z, hz⟩ : ∃ z : Profile Atom n 2, evaluate ht (A z) (literal r k) = 0 := by
      rcases Fin.exists_fin_two.mp ⟨((k : ℕ) : Fin 2), rfl⟩ with hk | hk
      · exact ⟨w₀, by rw [evaluate_literal, h₀, hk, add_zero]⟩
      · exact ⟨w₁, by rw [evaluate_literal, h₁, hk]; decide⟩
    -- A profile `y₀` in which every individual values `¬ᶜ q` as `0`.
    let y₀ : Profile Atom n 2 := fun _ _ => -((c : ℕ) : Fin 2)
    have hy₀ : ∀ i, evaluate ht (y₀ i) (literal q c) = 0 := fun i => by
      rw [evaluate_literal, neg_add_cancel]
    have hqY : literal q c ∈ Y.val := hcl₂ q hq c hc
    have h := min_aggregate_eq hind hqr.symm hr hqY (hcl₃ _ _ _ _ hr hqY)
      (v₁ := v) (w₁ := v) (v₂ := z) (w₂ := y₀) fun i => by
        rw [hv i, hy₀ i, min_eq_zero.mpr (Or.inl rfl), min_eq_zero.mpr (Or.inr rfl)]
    rw [hz, min_eq_zero.mpr (Or.inl rfl)] at h
    exact (min_eq_zero.mp h).elim hne hcv
  · exact aggregate_eq_zero_of_witnesses hind hrp hr hlp (hcl₃ _ _ _ _ hr hlp)
      (w₀ := w₀) (w₁ := w₁) (by rw [evaluate_literal, h₀]; rfl)
      (by rw [evaluate_literal, h₁]; decide) hv

end Dictatorship

/-! ### The theorems -/

/-- **Responsiveness and independence characterize dictatorships.** Let a finite set of
individuals `1, …, n`, `n ≥ 1`, judge propositions in Post's `t`-valued logic, `t ≥ 2`, and let
`Y` be an atomically closed agenda with at least two atomic propositions. Then an aggregation
function, mapping each profile of individual valuations to a collective valuation, is responsive
and independent of irrelevant alternatives if and only if it is a dictatorship.

Source: M. Pauly and M. van Hees, *Logical Constraints on Judgement Aggregation*, Journal of
Philosophical Logic 35(6) (2006), 569–585, Section 4, Theorem 2, with Lemmas 1–3 (the published
version, in the University of Groningen repository, the version read). -/
theorem responsive_and_independent_iff_dictatorship {n t : ℕ} (hn : 1 ≤ n) (ht : 2 ≤ t)
    (Y : Agenda Atom) (A : Profile Atom n t → Valuation Atom t)
    (hcl : (valuationAggregationPredicates n t hn ht Y A).1.atomicallyClosed)
    (hnt : (atomicAgenda Y).Nontrivial) :
    (valuationAggregationPredicates n t hn ht Y A).1.responsive ∧
        (valuationAggregationPredicates n t hn ht Y A).1.independent ↔
      (valuationAggregationPredicates n t hn ht Y A).1.dictatorship := by
  have : NeZero t := ⟨by omega⟩
  set P := valuationAggregationPredicates n t hn ht Y A with hP
  constructor
  · rintro ⟨hresp, hind⟩
    exact P.2.2.2.2.2.2.2.mpr (dictatorship_of_aggregate_eq_zero hcl hnt hind
      (aggregate_eq_zero_of_responsive hcl hind hresp))
  · intro hd
    obtain ⟨i, hi⟩ := P.2.2.2.2.2.2.2.mp hd
    obtain ⟨p, hp, q, hq, hpq⟩ := hnt
    refine ⟨P.2.2.2.1.mpr ⟨p, q, 0, 0, hpq, hp, hq, ?_, ?_, ?_, ?_⟩,
      P.2.2.1.mpr fun φ hφ v w h => by rw [hi v φ hφ, hi w φ hφ, h i]⟩
    · exact ⟨fun _ _ => 0, by rw [hi _ (literal p 0) hp]; rfl⟩
    · refine ⟨fun _ _ => 1, ?_⟩
      rw [hi _ (literal p 0) hp]
      change (1 : Fin t).val ≠ 0
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      exact one_ne_zero
    · exact ⟨fun _ _ => 0, by rw [hi _ (literal q 0) hq]; rfl⟩
    · refine ⟨fun _ _ => 1, ?_⟩
      rw [hi _ (literal q 0) hq]
      change (1 : Fin t).val ≠ 0
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      exact one_ne_zero

/-- **Weak responsiveness and independence characterize dictatorships in two-valued logic.** Let
a finite set of individuals `1, …, n`, `n ≥ 1`, judge propositions in two-valued logic, with
classical negation and conjunction, and let `Y` be an atomically closed agenda with at least two
atomic propositions. Then an aggregation function, mapping each profile of individual valuations
to a collective valuation, is weakly responsive and independent of irrelevant alternatives if and
only if it is a dictatorship.

Source: M. Pauly and M. van Hees, *Logical Constraints on Judgement Aggregation*, Journal of
Philosophical Logic 35(6) (2006), 569–585, Section 4, Theorem 3 (the published version, in the
University of Groningen repository, the version read). -/
theorem weaklyResponsive_and_independent_iff_dictatorship {n : ℕ} (hn : 1 ≤ n)
    (Y : Agenda Atom) (A : Profile Atom n 2 → Valuation Atom 2)
    (hcl : (valuationAggregationPredicates n 2 hn le_rfl Y A).1.atomicallyClosed)
    (hnt : (atomicAgenda Y).Nontrivial) :
    (valuationAggregationPredicates n 2 hn le_rfl Y A).1.weaklyResponsive ∧
        (valuationAggregationPredicates n 2 hn le_rfl Y A).1.independent ↔
      (valuationAggregationPredicates n 2 hn le_rfl Y A).1.dictatorship := by
  set P := valuationAggregationPredicates n 2 hn le_rfl Y A with hP
  constructor
  · rintro ⟨hwr, hind⟩
    exact P.2.2.2.2.2.2.2.mpr (dictatorship_of_aggregate_eq_zero hcl hnt hind
      (aggregate_eq_zero_of_weaklyResponsive hcl hnt hind hwr))
  · intro hd
    obtain ⟨i, hi⟩ := P.2.2.2.2.2.2.2.mp hd
    obtain ⟨p, hp, -⟩ := hnt
    refine ⟨P.2.2.2.2.2.2.1.mpr ⟨fun _ _ => 0, fun _ _ => 1, .atom p, hp, ?_⟩,
      P.2.2.1.mpr fun φ hφ v w h => by rw [hi v φ hφ, hi w φ hφ, h i]⟩
    rw [hi _ _ hp, hi _ _ hp]
    change (0 : Fin 2) ≠ 1
    decide

/-- **No anonymous and systematic aggregation of two-valued valuations.** Let at least two
individuals judge propositions in two-valued logic, with classical negation and conjunction, and
let the agenda contain `p`, `q`, `p ∧ q` and `¬(p ∧ q)` for two distinct atomic propositions `p`
and `q`. Then no aggregation function, mapping each profile of individual valuations to a
collective valuation, is both anonymous and systematic.

Source's version: Pauly and van Hees state this theorem without the hypothesis that there are at
least two individuals, their electorates having at least one individual.

Source: M. Pauly and M. van Hees, *Logical Constraints on Judgement Aggregation*, Journal of
Philosophical Logic 35(6) (2006), 569–585, Section 3, Theorem 1, attributed there to C. List and
P. Pettit, *Economics and Philosophy* 18 (2002) (the published version, in the University of
Groningen repository, the version read). -/
theorem not_anonymous_and_systematic {n : ℕ} (hn : 2 ≤ n) (Y : Agenda Atom)
    (A : Profile Atom n 2 → Valuation Atom 2) {p q : Atom} (hpq : p ≠ q)
    (hp : Formula.atom p ∈ Y.val) (hq : Formula.atom q ∈ Y.val)
    (hc : Formula.conj (.atom p) (.atom q) ∈ Y.val)
    (hnc : Formula.neg (.conj (.atom p) (.atom q)) ∈ Y.val) :
    ¬ ((valuationAggregationPredicates n 2 (Nat.le_of_succ_le hn) le_rfl Y A).1.anonymous ∧
      (valuationAggregationPredicates n 2 (Nat.le_of_succ_le hn) le_rfl Y A).1.systematic) := by
  set P := valuationAggregationPredicates n 2 (Nat.le_of_succ_le hn) le_rfl Y A with hP
  rintro ⟨hanon, hsys⟩
  have hanon' := P.2.2.2.2.1.mp hanon
  obtain ⟨D, hD⟩ := P.2.2.2.2.2.1.mp hsys
  -- The decision method at the profile `pairProfile p x y`.
  have hDp : ∀ x y : Fin n → Fin 2, A (pairProfile p x y) p = D x := fun x y => by
    have := hD (pairProfile p x y) _ hp
    simp only [evaluate, pairProfile_left] at this
    exact this
  have hDq : ∀ x y : Fin n → Fin 2, A (pairProfile p x y) q = D y := fun x y => by
    have := hD (pairProfile p x y) _ hq
    simp only [evaluate, pairProfile_right hpq.symm] at this
    exact this
  -- It commutes with minima, with negation, and with permutations of the individuals.
  have hmin : ∀ x y : Fin n → Fin 2, D (fun i => min (x i) (y i)) = min (D x) (D y) :=
    fun x y => by
      have := hD (pairProfile p x y) _ hc
      simp only [evaluate, pairProfile_left, pairProfile_right hpq.symm, hDp, hDq] at this
      exact this.symm
  have hneg : ∀ z : Fin n → Fin 2, D (fun i => z i + 1) = D z + 1 := fun z => by
    have := hD (pairProfile p z z) _ hnc
    simp only [evaluate, pairProfile_left, pairProfile_right hpq.symm, hDp, hDq,
      min_self] at this
    exact this.symm
  have hsymm : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → Fin 2), D (fun i => x (σ i)) = D x :=
    fun σ x => by
      have h := hanon' σ (pairProfile p x x) _ hp
      simp only [evaluate] at h
      rw [hDp, show (fun i => pairProfile p x x (σ i)) = pairProfile p (fun i => x (σ i))
        (fun i => x (σ i)) from funext fun i => funext fun r => by
          classical simp [pairProfile], hDp] at h
      exact h.symm
  have hmax : ∀ x y : Fin n → Fin 2, D (fun i => max (x i) (y i)) = max (D x) (D y) :=
    fun x y => by
      have e : ∀ a b : Fin 2, max a b = min (a + 1) (b + 1) + 1 := by decide
      have e' : ∀ a : Fin 2, a = a + 1 + 1 := by decide
      rw [show (fun i => max (x i) (y i)) = fun i => min (x i + 1) (y i + 1) + 1 from
        funext fun i => e _ _, hneg, hmin, hneg, hneg, ← e]
  -- The unanimous profiles.
  have h01 : D (fun _ => 0) = 0 ∧ D (fun _ => 1) = 1 := by
    have h1 : D (fun _ => 1) = D (fun _ => 0) + 1 := hneg fun _ => 0
    have h0 : D (fun _ => 0) = min (D fun _ => 0) (D fun _ => 1) := by
      rw [← hmin]
      congr 1
    rw [h1] at h0
    have key : ∀ a : Fin 2, a = min a (a + 1) → a = 0 := by decide
    have := key _ h0
    exact ⟨this, by rw [h1, this]; decide⟩
  -- The indicator profiles of single individuals all get the value `a`.
  let e : Fin n → Fin n → Fin 2 := fun i j => if j = i then 1 else 0
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have he : ∀ i, D (e i) = D (e i₀) := fun i => by
    rw [← hsymm (Equiv.swap i₀ i) (e i₀)]
    congr 1
    funext j
    simp only [e, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  have ha : D (e i₀) = 0 := by
    have h := hmin (e i₀) (e i₁)
    have h0 : (fun j => min (e i₀ j) (e i₁ j)) = fun _ => 0 := funext fun j => by
      simp only [e]
      split_ifs with h₀ h₁ <;> first | rfl | exact absurd (h₀.symm.trans h₁) (by simp [i₀, i₁])
    rw [h0, h01.1, he i₁, min_self] at h
    exact h.symm
  -- The indicator profile of every nonempty set of individuals gets the value `0`.
  have hS : ∀ S : Finset (Fin n), S.Nonempty →
      D (fun j => if j ∈ S then (1 : Fin 2) else 0) = 0 := by
    intro S hS
    induction hS using Finset.Nonempty.cons_induction with
    | singleton i =>
      rw [show (fun j => if j ∈ ({i} : Finset (Fin n)) then (1 : Fin 2) else 0) = e i from
        funext fun j => by simp [e], he i, ha]
    | cons i S hiS hS ih =>
      rw [show (fun j => if j ∈ Finset.cons i S hiS then (1 : Fin 2) else 0) =
          fun j => max (e i j) (if j ∈ S then 1 else 0) from funext fun j => by
            simp only [Finset.mem_cons, e]
            split_ifs <;> simp_all, hmax, ih, he i, ha, max_self]
  have := hS Finset.univ ⟨i₀, Finset.mem_univ _⟩
  simp only [Finset.mem_univ, ite_true] at this
  rw [h01.2] at this
  exact absurd this (by decide)

end MathlibExt.GameTheory.PostLogic
