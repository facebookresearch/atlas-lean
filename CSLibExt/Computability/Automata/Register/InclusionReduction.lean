/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.InclusionReductionConstruction

/-!
# Reducing language containment of register automata to universality of URA: correctness

Correctness of the reduction `InclusionReduction.reduce` of
`CSLibExt.Computability.Automata.Register.InclusionReductionConstruction`, and Theorem 4 of Klin,
Lasota, and Toruńczyk (FoSSaCS 2021, §7) relative to any universality procedure for unambiguous
register automata.

## Main definitions

* `InclusionReduction.enc`, `InclusionReduction.under`: codes of annotated words and their
  underlying data words.
* `InclusionReduction.AnnotOK`: annotated accepting runs.
* `InclusionReduction.UniversalityDecider`: the specification of a universality procedure for
  unambiguous register automata over the equality atoms `ℕ`.
* `InclusionReduction.containmentDecider`, `InclusionReduction.equivalenceDecider`: the induced
  procedures for containment and equality.

## Main results

* `InclusionReduction.mem_language_reduce`: the language of `reduce A B`.
* `InclusionReduction.reduce_universal_iff`: `reduce A B` is universal iff `L(A) ⊆ L(B)`.
* `InclusionReduction.reduce_isUnambiguous`: if `B` is unambiguous, so is `reduce A B` (for every
  `A`).
* `InclusionReduction.containmentDecider_correct`, `InclusionReduction.equivalenceDecider_correct`:
  Theorem 4 of Klin, Lasota, and Toruńczyk relative to any universality procedure for URA.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Section 7 (Theorem 4).
* L. Clemente and C. Barloy, *Bidimensional linear recursive sequences and universality of
  unambiguous register automata*, Lemma 8.
-/

@[expose] public section

namespace Cslib.Automata.Register

namespace InclusionReduction

variable {Atom : Type*} {rA rB : ℕ} {Sig : ℕ → Type*} {S QA QB : Type*}

variable [DecidableEq S] [DecidableEq QA] [DecidableEq QB]

section Semantics

open RegisterAutomaton

variable {M : RelStructure Sig Atom} {A : ListDesc Sig S QA rA} {B : ListDesc Sig S QB rB}

/-! ### Codes of annotated words -/

/-- The code of an annotated word: each letter `(k, a)` (atom `a` read with the `A`-rule of index
`k`) becomes the two letters `(some k, a) (none, a)`. -/
def enc {n : ℕ} : List (Fin n × Atom) → List (Option (Fin n) × Atom)
  | [] => []
  | (k, a) :: v => (some k, a) :: (none, a) :: enc v

theorem enc_injective {n : ℕ} : Function.Injective (enc : List (Fin n × Atom) → _) := by
  intro v₁ v₂ h
  induction v₁ generalizing v₂ with
  | nil =>
    cases v₂ with
    | nil => rfl
    | cons p v => simp [enc] at h
  | cons p v ih =>
    cases v₂ with
    | nil => simp [enc] at h
    | cons p' v' =>
      obtain ⟨k, a⟩ := p
      obtain ⟨k', a'⟩ := p'
      simp only [enc, List.cons.injEq, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, -, h⟩ := h
      rw [ih h]

theorem enc_eq_nil {n : ℕ} {v : List (Fin n × Atom)} : enc v = [] ↔ v = [] := by
  cases v with
  | nil => simp [enc]
  | cons p v =>
    obtain ⟨k, a⟩ := p
    simp [enc]

theorem enc_ne_none_cons {n : ℕ} {v : List (Fin n × Atom)} {x : Atom}
    {u : List (Option (Fin n) × Atom)} : enc v ≠ (none, x) :: u := by
  cases v with
  | nil => simp [enc]
  | cons p v =>
    obtain ⟨k, a⟩ := p
    simp [enc]

theorem enc_eq_some_cons {n : ℕ} {v : List (Fin n × Atom)} {k : Fin n} {x : Atom}
    {u : List (Option (Fin n) × Atom)} (h : enc v = (some k, x) :: u) :
    ∃ v', v = (k, x) :: v' ∧ u = (none, x) :: enc v' := by
  cases v with
  | nil => simp [enc] at h
  | cons p v =>
    obtain ⟨k', x'⟩ := p
    simp only [enc, List.cons.injEq, Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    exact ⟨v, rfl, h.symm⟩

/-- Replace each rule index by the corresponding `A`-rule's label and keep its input atom, in
order. -/
def under (A : ListDesc Sig S QA rA) (v : List (Fin A.rules.length × Atom)) : List (S × Atom) :=
  v.map fun p => ((ruleA A p.1).label, p.2)

omit [DecidableEq S] [DecidableEq QA] [DecidableEq QB] in
@[simp]
theorem under_nil : under A ([] : List (Fin A.rules.length × Atom)) = [] := rfl

omit [DecidableEq S] [DecidableEq QA] [DecidableEq QB] in
@[simp]
theorem under_cons (k : Fin A.rules.length) (x : Atom) (v : List (Fin A.rules.length × Atom)) :
    under A ((k, x) :: v) = ((ruleA A k).label, x) :: under A v := rfl

/-- The annotated word follows enabled rules from valuation `a` and ends in an accepting state. Its
starting state is the destination of the previous rule when `last = some k`, and may be any initial
state when `last = none`. -/
def AnnotOK (M : RelStructure Sig Atom) (A : ListDesc Sig S QA rA) :
    Option (Fin A.rules.length) → (Fin rA → Option Atom) → List (Fin A.rules.length × Atom) →
      Prop
  | last, _, [] => AccOK A last
  | last, a, (k, x) :: v =>
    SrcOK A last k ∧ QFFormula.evalPartial M a x (ruleA A k).guard ∧
      AnnotOK M A (some k) (Config.update a (ruleA A k).store x) v

omit [DecidableEq S] [DecidableEq QA] [DecidableEq QB] in
/-- Annotated accepting runs are the accepting runs of `A`. -/
theorem exists_annotOK_iff (w : List (S × Atom)) :
    ∀ (last : Option (Fin A.rules.length)) (a : Fin rA → Option Atom),
      (∃ v, under A v = w ∧ AnnotOK M A last a v) ↔
        ∃ q, StartOK A last q ∧ w ∈ (A.toRA M).configLang ⟨q, a⟩ := by
  induction w with
  | nil =>
    intro last a
    simp only [mem_configLang_nil, ListDesc.mem_toRA_accept]
    constructor
    · rintro ⟨v, hv, h⟩
      have hv' : v = [] := List.map_eq_nil_iff.mp hv
      subst hv'
      exact (accOK_iff A last).mp h
    · intro h
      exact ⟨[], rfl, (accOK_iff A last).mpr h⟩
  | cons p w ih =>
    intro last a
    obtain ⟨s, x⟩ := p
    constructor
    · rintro ⟨v, hv, h⟩
      cases v with
      | nil => simp [under] at hv
      | cons q v =>
        obtain ⟨k, x'⟩ := q
        simp only [under_cons, List.cons.injEq, Prod.mk.injEq] at hv
        obtain ⟨⟨hs, rfl⟩, hv⟩ := hv
        obtain ⟨hsrc, hg, h⟩ := h
        obtain ⟨q', hq', hw⟩ := (ih (some k) _).mp ⟨v, hv, h⟩
        refine ⟨(ruleA A k).src, hsrc, ?_⟩
        rw [mem_configLang_cons]
        refine ⟨⟨q', _⟩, ⟨ruleA A k, ?_, rfl, hs, hq'.symm, hg, rfl⟩, hw⟩
        simp [ruleA]
    · rintro ⟨q, hq, hw⟩
      rw [mem_configLang_cons] at hw
      obtain ⟨c₁, ⟨t, ht, hsrc, hlab, hdst, hg, hregs⟩, hw⟩ := hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((ListDesc.mem_toRA_rules _ _).mp ht)
      let k : Fin A.rules.length := ⟨i, hi⟩
      obtain ⟨v, hv, h⟩ := (ih (some k) c₁.regs).mpr ⟨c₁.state, hdst.symm, hw⟩
      refine ⟨(k, x) :: v, ?_, ?_, hg, ?_⟩
      · simp only [under_cons, hv]
        exact congrArg (· :: w) (Prod.ext hlab rfl)
      · change A.rules[i].src = _ at hsrc
        cases last with
        | none => simpa [SrcOK, StartOK, ruleA, k, hsrc] using hq
        | some k' => simpa [SrcOK, StartOK, ruleA, k, hsrc] using hq
      · rw [hregs] at h
        exact h

omit [DecidableEq S] [DecidableEq QA] [DecidableEq QB] in
/-- `w ∈ L(A)` iff `w` underlies an annotated accepting run of `A`. -/
theorem mem_language_iff_annot (w : List (S × Atom)) :
    w ∈ (A.toRA M).language ↔ ∃ v, under A v = w ∧ AnnotOK M A none (fun _ => none) v := by
  rw [RegisterAutomaton.mem_language_iff]
  change (∃ q₀ ∈ (A.toRA M).init, w ∈ (A.toRA M).configLang (Config.init q₀)) ↔ _
  rw [exists_annotOK_iff]
  rfl

/-! ### Defined registers -/

/-- `d` records exactly the defined `A`-registers of `R`. -/
def DefInv (rB : ℕ) (d : Fin rA → Bool) (R : Fin (rA + rB + 1) → Option Atom) : Prop :=
  ∀ i, d i = (R (embA rB i)).isSome

omit [DecidableEq S] [DecidableEq QA] in
theorem DefInv.update {d : Fin rA → Bool} {R : Fin (rA + rB + 1) → Option Atom}
    (h : DefInv rB d R) (t : TransitionRule QA S Sig rA) (x : Atom) :
    DefInv rB (updDef d t.store) (Config.update R (some (copyReg rB t)) x) := by
  intro i
  have e := congrFun (aPart_update_copyReg R t x) i
  simp only [aPart] at e
  rw [e]
  cases hst : t.store with
  | none => exact h i
  | some j =>
    by_cases hij : i = j
    · subst hij
      simp [updDef, Config.update]
    · simp only [updDef, Config.update, Function.update_of_ne hij]
      exact h i

theorem defined_of_subset {d : Fin rA → Bool} {R : Fin (rA + rB + 1) → Option Atom}
    (h : DefInv rB d R) {g : QFFormula Sig rA} (hs : g.usedRegs ⊆ dset d) :
    ∀ i ∈ g.usedRegs, (aPart rB R i).isSome := fun i hi => by
  have hd := (Finset.mem_filter.mp (hs hi)).2
  rw [h i] at hd
  exact hd

theorem subset_of_evalPartial {d : Fin rA → Bool} {R : Fin (rA + rB + 1) → Option Atom}
    (h : DefInv rB d R) {g : QFFormula Sig rA} {x : Atom}
    (hg : QFFormula.evalPartial M (aPart rB R) x g) : g.usedRegs ⊆ dset d := fun i hi =>
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h i]; exact hg.1 i hi⟩

/-! ### The languages of the components -/

theorem mem_configLang_sink (R : Fin (rA + rB + 1) → Option Atom)
    (u : List (Option (Fin A.rules.length) × Atom)) :
    u ∈ ((reduce A B).toRA M).configLang ⟨.sink, R⟩ := by
  induction u with
  | nil => exact (mem_configLang_nil _ _).mpr sink_mem_accept
  | cons p u ih => exact (mem_configLang_cons _ _ _ _).mpr ⟨_, step_sink.mpr rfl, ih⟩

/-- The deterministic component accepts exactly the words that are not codes of accepting
annotated runs of `A`. -/
theorem badLang (u : List (Option (Fin A.rules.length) × Atom)) :
    (∀ last d (R : Fin (rA + rB + 1) → Option Atom), DefInv rB d R →
      (u ∈ ((reduce A B).toRA M).configLang ⟨.bad last d false, R⟩ ↔
        ¬∃ v, enc v = u ∧ AnnotOK M A last (aPart rB R) v)) ∧
    (∀ last d (R : Fin (rA + rB + 1) → Option Atom), DefInv rB d R →
      (R (crOf A rB last)).isSome →
      (u ∈ ((reduce A B).toRA M).configLang ⟨.bad last d true, R⟩ ↔
        ¬∃ x v, u = (none, x) :: enc v ∧ R (crOf A rB last) = some x ∧
          AnnotOK M A last (aPart rB R) v)) := by
  induction u with
  | nil =>
    refine ⟨fun last d R _ => ?_, fun last d R _ _ => ?_⟩
    · rw [mem_configLang_nil]
      simp only [ListDesc.mem_toRA_accept, bad_mem_accept_iff]
      constructor
      · rintro hn ⟨v, hv, h⟩
        rw [enc_eq_nil] at hv
        subst hv
        exact hn h
      · rintro hn h
        exact hn ⟨[], rfl, h⟩
    · rw [mem_configLang_nil]
      simp only [ListDesc.mem_toRA_accept, badp_mem_accept, true_iff]
      rintro ⟨x, v, h, -⟩
      simp at h
  | cons p u ih =>
    obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨l, x⟩ := p
    refine ⟨fun last d R hd => ?_, fun last d R hd hs => ?_⟩
    · rw [mem_configLang_cons]
      cases l with
      | none =>
        simp only [step_bad_none, exists_eq_left]
        refine iff_of_true (mem_configLang_sink _ _) ?_
        rintro ⟨v, hv, -⟩
        exact enc_ne_none_cons hv
      | some k =>
        by_cases hc : SrcOK A last k ∧ (ruleA A k).guard.usedRegs ⊆ dset d
        · simp only [step_bad_fresh_ok hc]
          constructor
          · rintro ⟨c₁, (⟨hg, rfl⟩ | ⟨hng, rfl⟩), hu⟩ ⟨v, hv, h⟩
            · have hu' := (ih2 (some k) _ _ (hd.update _ x) (by simp [crOf])).mp hu
              obtain ⟨v', rfl, rfl⟩ := enc_eq_some_cons hv
              apply hu'
              refine ⟨x, v', rfl, by simp [crOf], ?_⟩
              rw [aPart_update_copyReg]
              exact h.2.2
            · obtain ⟨v', rfl, rfl⟩ := enc_eq_some_cons hv
              rw [QFFormula.evalPartial_neg_iff, evalPartial_renameA] at hng
              exact hng.2 h.2.1
          · intro hn
            by_cases hg : QFFormula.evalPartial M (aPart rB R) x (ruleA A k).guard
            · refine ⟨_, Or.inl ⟨(evalPartial_renameA _ _ _).mpr hg, rfl⟩, ?_⟩
              refine (ih2 (some k) _ _ (hd.update _ x) (by simp [crOf])).mpr ?_
              rintro ⟨x', v, hu, hx, h⟩
              simp only [crOf, update_copyReg_self, Option.some.injEq] at hx
              subst hx
              apply hn
              refine ⟨(k, x) :: v, by simp [enc, hu], hc.1, hg, ?_⟩
              rwa [aPart_update_copyReg] at h
            · refine ⟨_, Or.inr ⟨?_, rfl⟩, mem_configLang_sink _ _⟩
              rw [QFFormula.evalPartial_neg_iff, evalPartial_renameA]
              refine ⟨?_, hg⟩
              intro i hi
              obtain ⟨j, hj, rfl⟩ := (QFFormula.mem_usedRegs_renameRegs _ _ _).mp hi
              exact defined_of_subset hd hc.2 j hj
        · simp only [step_bad_fresh_not hc, exists_eq_left]
          refine iff_of_true (mem_configLang_sink _ _) ?_
          rintro ⟨v, hv, h⟩
          obtain ⟨v', rfl, rfl⟩ := enc_eq_some_cons hv
          exact hc ⟨h.1, subset_of_evalPartial hd h.2.1⟩
    · rw [mem_configLang_cons]
      cases l with
      | some k =>
        simp only [step_badp_some, exists_eq_left]
        refine iff_of_true (mem_configLang_sink _ _) ?_
        rintro ⟨x', v, h, -⟩
        simp at h
      | none =>
        simp only [step_badp_none]
        constructor
        · rintro ⟨c₁, (⟨hx, rfl⟩ | ⟨hng, rfl⟩), hu⟩ ⟨x', v, hu', hx', h⟩
          · simp only [List.cons.injEq, Prod.mk.injEq, true_and] at hu'
            obtain ⟨rfl, rfl⟩ := hu'
            exact (ih1 last d R hd).mp hu ⟨v, rfl, h⟩
          · simp only [List.cons.injEq, Prod.mk.injEq, true_and] at hu'
            obtain ⟨rfl, rfl⟩ := hu'
            rw [QFFormula.evalPartial_neg_iff, QFFormula.evalPartial_eq_input_iff] at hng
            exact hng.2 hx'
        · intro hn
          by_cases hx : R (crOf A rB last) = some x
          · refine ⟨_, Or.inl ⟨hx, rfl⟩, (ih1 last d R hd).mpr ?_⟩
            rintro ⟨v, rfl, h⟩
            exact hn ⟨x, v, rfl, hx, h⟩
          · refine ⟨_, Or.inr ⟨?_, rfl⟩, mem_configLang_sink _ _⟩
            rw [QFFormula.evalPartial_neg_iff, QFFormula.evalPartial_eq_input_iff]
            refine ⟨?_, hx⟩
            intro i hi
            simp only [QFFormula.usedRegs, Option.toFinset_none, Option.toFinset_some,
              Finset.empty_union, Finset.mem_singleton] at hi
            subst hi
            exact hs

/-- The simulating component accepts exactly the codes of accepting annotated runs of `A` whose
underlying word is accepted by `B`. -/
theorem goodLang (u : List (Option (Fin A.rules.length) × Atom)) :
    (∀ last (qb : QB) (R : Fin (rA + rB + 1) → Option Atom),
      (u ∈ ((reduce A B).toRA M).configLang ⟨.good last false qb, R⟩ ↔
        ∃ v, enc v = u ∧ AnnotOK M A last (aPart rB R) v ∧
          under A v ∈ (B.toRA M).configLang ⟨qb, bPart rA R⟩)) ∧
    (∀ k (qb : QB) (R : Fin (rA + rB + 1) → Option Atom),
      (u ∈ ((reduce A B).toRA M).configLang ⟨.good (some k) true qb, R⟩ ↔
        ∃ x v, u = (none, x) :: enc v ∧ R (copyReg rB (ruleA A k)) = some x ∧
          AnnotOK M A (some k) (aPart rB R) v ∧
          ((ruleA A k).label, x) :: under A v ∈ (B.toRA M).configLang ⟨qb, bPart rA R⟩)) := by
  induction u with
  | nil =>
    refine ⟨fun last qb R => ?_, fun k qb R => ?_⟩
    · rw [mem_configLang_nil]
      simp only [ListDesc.mem_toRA_accept, good_mem_accept_iff]
      constructor
      · rintro ⟨hl, hq⟩
        exact ⟨[], rfl, hl, (mem_configLang_nil _ _).mpr hq⟩
      · rintro ⟨v, hv, h, hb⟩
        rw [enc_eq_nil] at hv
        subst hv
        exact ⟨h, (mem_configLang_nil _ _).mp hb⟩
    · rw [mem_configLang_nil]
      simp only [ListDesc.mem_toRA_accept]
      refine iff_of_false (goodp_not_mem_accept _ _) ?_
      rintro ⟨x, v, h, -⟩
      simp at h
  | cons p u ih =>
    obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨l, x⟩ := p
    refine ⟨fun last qb R => ?_, fun k qb R => ?_⟩
    · rw [mem_configLang_cons]
      cases l with
      | none =>
        refine iff_of_false ?_ ?_
        · rintro ⟨c₁, hs, -⟩
          exact not_step_good_none hs
        · rintro ⟨v, hv, -⟩
          exact enc_ne_none_cons hv
      | some k =>
        by_cases hqb : qb ∈ bStates B
        swap
        · refine iff_of_false (fun ⟨_, hs, _⟩ => hqb (mem_bStates_of_step hs)) ?_
          rintro ⟨v, hv, -, hb⟩
          obtain ⟨v', rfl, -⟩ := enc_eq_some_cons hv
          exact hqb (mem_bStates_of_mem_configLang_cons hb)
        simp only [step_good_fresh hqb]
        constructor
        · rintro ⟨c₁, ⟨hsrc, hg, rfl⟩, hu⟩
          obtain ⟨x', v, rfl, hx, h, hb⟩ := (ih2 k qb _).mp hu
          simp only [update_copyReg_self, Option.some.injEq] at hx
          subst hx
          refine ⟨(k, x) :: v, rfl, ⟨hsrc, hg, ?_⟩, ?_⟩
          · rwa [aPart_update_copyReg] at h
          · rwa [bPart_update_copyReg] at hb
        · rintro ⟨v, hv, h, hb⟩
          obtain ⟨v', rfl, rfl⟩ := enc_eq_some_cons hv
          obtain ⟨hsrc, hg, h⟩ := h
          refine ⟨_, ⟨hsrc, hg, rfl⟩, (ih2 k qb _).mpr ⟨x, v', rfl, by simp, ?_, ?_⟩⟩
          · rwa [aPart_update_copyReg]
          · rwa [bPart_update_copyReg]
    · rw [mem_configLang_cons]
      cases l with
      | some k' =>
        refine iff_of_false ?_ ?_
        · rintro ⟨c₁, hs, -⟩
          exact not_step_goodp_some hs
        · rintro ⟨x', v, h, -⟩
          simp at h
      | none =>
        by_cases hqb : qb ∈ bStates B
        swap
        · refine iff_of_false (fun ⟨_, hs, _⟩ => hqb (mem_bStates_of_step hs)) ?_
          rintro ⟨x', v, -, -, -, hbv⟩
          exact hqb (mem_bStates_of_mem_configLang_cons hbv)
        simp only [step_goodp_none hqb]
        constructor
        · rintro ⟨c₁, ⟨b, hb, hsrc, hlab, hx, hg, rfl⟩, hu⟩
          obtain ⟨v, rfl, h, hbv⟩ := (ih1 (some k) b.dst _).mp hu
          refine ⟨x, v, rfl, hx, by rwa [aPart_update_embB] at h, ?_⟩
          rw [mem_configLang_cons]
          refine ⟨⟨b.dst, Config.update (bPart rA R) b.store x⟩, ⟨b, hb, hsrc, hlab, rfl, hg, rfl⟩,
            ?_⟩
          rwa [bPart_update_embB] at hbv
        · rintro ⟨x', v, hu, hx, h, hbv⟩
          simp only [List.cons.injEq, Prod.mk.injEq, true_and] at hu
          obtain ⟨rfl, rfl⟩ := hu
          rw [mem_configLang_cons] at hbv
          obtain ⟨c₁, ⟨b, hb, hsrc, hlab, hdst, hg, hregs⟩, hbv⟩ := hbv
          have hc₁ : c₁ = ⟨b.dst, Config.update (bPart rA R) b.store x⟩ :=
            Config.ext hdst.symm hregs
          subst hc₁
          refine ⟨_, ⟨b, hb, hsrc, hlab, hx, hg, rfl⟩,
            (ih1 (some k) b.dst _).mpr ⟨v, rfl, ?_, ?_⟩⟩
          · rwa [aPart_update_embB]
          · rwa [bPart_update_embB]

/-- **The language of the reduction.** A word is accepted iff it is not the code of an accepting
annotated run of `A`, or it is the code of one whose underlying word lies in `L(B)`. -/
theorem mem_language_reduce (u : List (Option (Fin A.rules.length) × Atom)) :
    u ∈ ((reduce A B).toRA M).language ↔
      (¬∃ v, enc v = u ∧ AnnotOK M A none (fun _ => none) v) ∨
        ∃ v, enc v = u ∧ AnnotOK M A none (fun _ => none) v ∧ under A v ∈ (B.toRA M).language := by
  rw [RegisterAutomaton.mem_language_iff]
  constructor
  · rintro ⟨σ, hσ, hu⟩
    rcases (mem_reduce_init σ).mp hσ with rfl | ⟨qb, hqb, rfl⟩
    · exact Or.inl (((badLang u).1 none _ (fun _ => none) (fun _ => rfl)).mp hu)
    · obtain ⟨v, hv, h, hb⟩ :=
        ((goodLang u).1 none qb (fun _ => none)).mp hu
      exact Or.inr ⟨v, hv, h, (RegisterAutomaton.mem_language_iff _ _).mpr ⟨qb, hqb, hb⟩⟩
  · rintro (h | ⟨v, hv, h, hb⟩)
    · exact ⟨_, (mem_reduce_init _).mpr (Or.inl rfl),
        ((badLang u).1 none _ (fun _ => none) (fun _ => rfl)).mpr h⟩
    · obtain ⟨qb, hqb, hb⟩ := (RegisterAutomaton.mem_language_iff _ _).mp hb
      exact ⟨_, (mem_reduce_init _).mpr (Or.inr ⟨qb, hqb, rfl⟩),
        ((goodLang u).1 none qb (fun _ => none)).mpr ⟨v, hv, h, hb⟩⟩

/-- **Correctness of the reduction.** `reduce A B` is universal iff `L(A) ⊆ L(B)`. -/
theorem reduce_universal_iff :
    ((reduce A B).toRA M).language = Set.univ ↔ (A.toRA M).language ≤ (B.toRA M).language := by
  constructor
  · intro h w hw
    obtain ⟨v, rfl, hv⟩ := (mem_language_iff_annot _).mp hw
    have hu : enc v ∈ ((reduce A B).toRA M).language := h ▸ Set.mem_univ _
    rcases (mem_language_reduce _).mp hu with hn | ⟨v', hv', -, hb⟩
    · exact absurd ⟨v, rfl, hv⟩ hn
    · rwa [enc_injective hv'] at hb
  · intro h
    refine Set.eq_univ_of_forall fun u => (mem_language_reduce u).mpr ?_
    by_cases hu : ∃ v, enc v = u ∧ AnnotOK M A none (fun _ => none) v
    · obtain ⟨v, hv, hann⟩ := hu
      exact Or.inr ⟨v, hv, hann, h ((mem_language_iff_annot _).mpr ⟨v, rfl, hann⟩)⟩
    · exact Or.inl hu

/-! ### Unambiguity -/

omit [DecidableEq S] [DecidableEq QA] [DecidableEq QB] in
/-- States of the deterministic component, including the sink. -/
def IsBadRegion {n : ℕ} : RedState n rA QB → Prop
  | .sink => True
  | .bad _ _ _ => True
  | .good _ _ _ => False

/-- The deterministic component is deterministic and closed under steps. -/
theorem step_det_bad {c c₁ c₂ : Config (RedState A.rules.length rA QB) Atom (rA + rB + 1)}
    {p : Option (Fin A.rules.length) × Atom} (hc : IsBadRegion c.state)
    (h₁ : ((reduce A B).toRA M).Step c p c₁) (h₂ : ((reduce A B).toRA M).Step c p c₂) :
    c₁ = c₂ ∧ IsBadRegion c₁.state := by
  obtain ⟨σ, R⟩ := c
  obtain ⟨l, x⟩ := p
  rcases σ with _ | ⟨last, d, _ | _⟩ | ⟨last, pend, qb⟩
  · rw [step_sink] at h₁ h₂
    subst h₁ h₂
    exact ⟨rfl, trivial⟩
  · cases l with
    | none =>
      rw [step_bad_none] at h₁ h₂
      subst h₁ h₂
      exact ⟨rfl, trivial⟩
    | some k =>
      by_cases hc' : SrcOK A last k ∧ (ruleA A k).guard.usedRegs ⊆ dset d
      · rw [step_bad_fresh_ok hc'] at h₁ h₂
        rcases h₁ with ⟨hg₁, rfl⟩ | ⟨hn₁, rfl⟩ <;> rcases h₂ with ⟨hg₂, rfl⟩ | ⟨hn₂, rfl⟩
        · exact ⟨rfl, trivial⟩
        · exact absurd hn₂ (QFFormula.not_evalPartial_neg_of_evalPartial hg₁)
        · exact absurd hn₁ (QFFormula.not_evalPartial_neg_of_evalPartial hg₂)
        · exact ⟨rfl, trivial⟩
      · rw [step_bad_fresh_not hc'] at h₁ h₂
        subst h₁ h₂
        exact ⟨rfl, trivial⟩
  · cases l with
    | some k =>
      rw [step_badp_some] at h₁ h₂
      subst h₁ h₂
      exact ⟨rfl, trivial⟩
    | none =>
      rw [step_badp_none] at h₁ h₂
      rcases h₁ with ⟨hx₁, rfl⟩ | ⟨hn₁, rfl⟩ <;> rcases h₂ with ⟨hx₂, rfl⟩ | ⟨hn₂, rfl⟩
      · exact ⟨rfl, trivial⟩
      · exact absurd hn₂ (QFFormula.not_evalPartial_neg_of_evalPartial
          ((QFFormula.evalPartial_eq_input_iff _ _ _ _).mpr hx₁))
      · exact absurd hn₁ (QFFormula.not_evalPartial_neg_of_evalPartial
          ((QFFormula.evalPartial_eq_input_iff _ _ _ _).mpr hx₂))
      · exact ⟨rfl, trivial⟩
  · exact hc.elim

/-- From a state of the deterministic component, every word has at most one trace. -/
theorem trace_det_bad {c : Config (RedState A.rules.length rA QB) Atom (rA + rB + 1)}
    {w : List (Option (Fin A.rules.length) × Atom)}
    {cs₁ cs₂ : List (Config (RedState A.rules.length rA QB) Atom (rA + rB + 1))}
    (hc : IsBadRegion c.state) (h₁ : ((reduce A B).toRA M).Trace c w cs₁)
    (h₂ : ((reduce A B).toRA M).Trace c w cs₂) : cs₁ = cs₂ := by
  induction h₁ generalizing cs₂ with
  | nil => exact (trace_nil_iff.mp h₂).symm
  | cons hs _ ih =>
    obtain ⟨c₁', cs', rfl, hs', ht'⟩ := trace_cons_iff.mp h₂
    obtain ⟨rfl, hreg⟩ := step_det_bad hc hs hs'
    rw [ih hreg ht']

omit [DecidableEq S] [DecidableEq QA] [DecidableEq QB] in
/-- The `B`-state of a state of the simulating component (`dflt` elsewhere). -/
def qbOr {n : ℕ} : RedState n rA QB → QB → QB
  | .good _ _ qb, _ => qb
  | _, dflt => dflt

omit [DecidableEq S] [DecidableEq QA] [DecidableEq QB] in
/-- The `B`-configurations after each copy letter of a trace of the simulating component. -/
def projB {n : ℕ} (dflt : QB) :
    List (Config (RedState n rA QB) Atom (rA + rB + 1)) → List (Config QB Atom rB)
  | _ :: c :: cs => ⟨qbOr c.state dflt, bPart rA c.regs⟩ :: projB dflt cs
  | _ => []

/-- An accepting trace of the simulating component projects to an accepting trace of `B` on the
underlying word. -/
theorem goodTrace_spec : ∀ (u : List (Option (Fin A.rules.length) × Atom))
    (last : Option (Fin A.rules.length)) (qb : QB) (R : Fin (rA + rB + 1) → Option Atom)
    (cs : List (Config (RedState A.rules.length rA QB) Atom (rA + rB + 1))) (dflt : QB),
    ((reduce A B).toRA M).Trace ⟨.good last false qb, R⟩ u cs →
    (lastConfig ⟨.good last false qb, R⟩ cs).state ∈ (reduce A B).accept →
    ∃ v, enc v = u ∧ (B.toRA M).Trace ⟨qb, bPart rA R⟩ (under A v) (projB dflt cs) ∧
      (lastConfig ⟨qb, bPart rA R⟩ (projB dflt cs)).state ∈ B.accept
  | [], last, qb, R, cs, dflt, ht, hacc => by
    rw [trace_nil_iff] at ht
    subst ht
    exact ⟨[], rfl, .nil _, ((good_mem_accept_iff _ _).mp hacc).2⟩
  | [p], last, qb, R, cs, dflt, ht, hacc => by
    obtain ⟨c₁, cs', rfl, hs, ht'⟩ := trace_cons_iff.mp ht
    rw [trace_nil_iff] at ht'
    subst ht'
    obtain ⟨l, x⟩ := p
    cases l with
    | none => exact absurd hs not_step_good_none
    | some k =>
      obtain ⟨-, -, rfl⟩ := (step_good_fresh (mem_bStates_of_step hs)).mp hs
      exact absurd hacc (goodp_not_mem_accept _ _)
  | p₁ :: p₂ :: u, last, qb, R, cs, dflt, ht, hacc => by
    obtain ⟨c₁, cs₁, rfl, hs₁, ht₁⟩ := trace_cons_iff.mp ht
    obtain ⟨c₂, cs₂, rfl, hs₂, ht₂⟩ := trace_cons_iff.mp ht₁
    obtain ⟨l₁, x⟩ := p₁
    cases l₁ with
    | none => exact absurd hs₁ not_step_good_none
    | some k =>
      have hqb := mem_bStates_of_step hs₁
      obtain ⟨-, -, rfl⟩ := (step_good_fresh hqb).mp hs₁
      obtain ⟨l₂, x₂⟩ := p₂
      cases l₂ with
      | some k' => exact absurd hs₂ not_step_goodp_some
      | none =>
        obtain ⟨b, hb, hbsrc, hblab, hx, hbg, rfl⟩ := (step_goodp_none hqb).mp hs₂
        simp only [update_copyReg_self, Option.some.injEq] at hx
        subst hx
        simp only [lastConfig_cons] at hacc
        obtain ⟨v, rfl, htB, haccB⟩ :=
          goodTrace_spec u (some k) b.dst _ cs₂ dflt ht₂ hacc
        refine ⟨(k, x) :: v, rfl, ?_, ?_⟩
        · refine .cons ⟨b, hb, hbsrc, hblab, rfl, ?_, ?_⟩ htB
          · rwa [bPart_update_copyReg] at hbg
          · change bPart rA (Config.update (Config.update R (some (copyReg rB (ruleA A k))) x)
              (b.store.map (embB rA)) x) = _
            rw [bPart_update_embB, bPart_update_copyReg]
        · exact haccB

/-- For a fixed input word and a fixed starting configuration in the simulating component with no
copy pending, two traces with the same projection to `B` are equal. -/
theorem goodTrace_det : ∀ (u : List (Option (Fin A.rules.length) × Atom))
    (last : Option (Fin A.rules.length)) (qb : QB) (R : Fin (rA + rB + 1) → Option Atom)
    (cs₁ cs₂ : List (Config (RedState A.rules.length rA QB) Atom (rA + rB + 1))) (dflt : QB),
    ((reduce A B).toRA M).Trace ⟨.good last false qb, R⟩ u cs₁ →
    ((reduce A B).toRA M).Trace ⟨.good last false qb, R⟩ u cs₂ →
    projB dflt cs₁ = projB dflt cs₂ → cs₁ = cs₂
  | [], _, _, _, _, _, _, h₁, h₂, _ =>
    (trace_nil_iff.mp h₁).trans (trace_nil_iff.mp h₂).symm
  | [p], last, qb, R, cs₁, cs₂, dflt, h₁, h₂, _ => by
    obtain ⟨c₁, cs₁', rfl, hs₁, ht₁⟩ := trace_cons_iff.mp h₁
    obtain ⟨c₂, cs₂', rfl, hs₂, ht₂⟩ := trace_cons_iff.mp h₂
    rw [trace_nil_iff] at ht₁ ht₂
    subst ht₁ ht₂
    obtain ⟨l, x⟩ := p
    cases l with
    | none => exact absurd hs₁ not_step_good_none
    | some k =>
      have hqb := mem_bStates_of_step hs₁
      obtain ⟨-, -, rfl⟩ := (step_good_fresh hqb).mp hs₁
      obtain ⟨-, -, rfl⟩ := (step_good_fresh hqb).mp hs₂
      rfl
  | p₁ :: p₂ :: u, last, qb, R, cs₁, cs₂, dflt, h₁, h₂, hp => by
    obtain ⟨c₁, rest₁, rfl, hs₁, hr₁⟩ := trace_cons_iff.mp h₁
    obtain ⟨d₁, cs₁, rfl, hs₁', ht₁⟩ := trace_cons_iff.mp hr₁
    obtain ⟨c₂, rest₂, rfl, hs₂, hr₂⟩ := trace_cons_iff.mp h₂
    obtain ⟨d₂, cs₂, rfl, hs₂', ht₂⟩ := trace_cons_iff.mp hr₂
    obtain ⟨l₁, x⟩ := p₁
    cases l₁ with
    | none => exact absurd hs₁ not_step_good_none
    | some k =>
      have hqb := mem_bStates_of_step hs₁
      obtain ⟨-, -, rfl⟩ := (step_good_fresh hqb).mp hs₁
      obtain ⟨-, -, rfl⟩ := (step_good_fresh hqb).mp hs₂
      obtain ⟨l₂, x₂⟩ := p₂
      cases l₂ with
      | some k' => exact absurd hs₁' not_step_goodp_some
      | none =>
        obtain ⟨b, hb, -, -, -, -, rfl⟩ := (step_goodp_none hqb).mp hs₁'
        obtain ⟨b', hb', -, -, -, -, rfl⟩ := (step_goodp_none hqb).mp hs₂'
        simp only [projB, qbOr, List.cons.injEq, Config.mk.injEq] at hp
        obtain ⟨⟨hdst, hbp⟩, htail⟩ := hp
        have key : (⟨.good (some k) false b'.dst, Config.update
            (Config.update R (some (copyReg rB (ruleA A k))) x) (b'.store.map (embB rA)) x₂⟩ :
              Config (RedState A.rules.length rA QB) Atom (rA + rB + 1)) =
            ⟨.good (some k) false b.dst, Config.update
              (Config.update R (some (copyReg rB (ruleA A k))) x) (b.store.map (embB rA)) x₂⟩ := by
          refine Config.ext (by simp [hdst]) (regs_ext ?_ hbp.symm ?_)
          · exact (aPart_update_embB _ _ _).trans (aPart_update_embB _ _ _).symm
          · exact (zReg_update_embB _ _ _).trans (zReg_update_embB _ _ _).symm
        rw [key] at ht₂ ⊢
        rw [goodTrace_det u (some k) b.dst _ cs₁ cs₂ dflt ht₁ ht₂ htail]

/-- **Unambiguity of the reduction.** If `B` is unambiguous, then so is `reduce A B`, for every
register automaton `A`. -/
theorem reduce_isUnambiguous (hB : (B.toRA M).IsUnambiguous) :
    ((reduce A B).toRA M).IsUnambiguous := by
  apply isUnambiguous_of_trace
  intro σ hσ σ' hσ' u cs cs' ht ht' hacc hacc'
  have hu := (mem_configLang_iff_trace _ _ _).mpr ⟨cs, ht, hacc⟩
  have hu' := (mem_configLang_iff_trace _ _ _).mpr ⟨cs', ht', hacc'⟩
  rcases (mem_reduce_init σ).mp hσ with rfl | ⟨qb, hqb, rfl⟩ <;>
    rcases (mem_reduce_init σ').mp hσ' with rfl | ⟨qb', hqb', rfl⟩
  · exact ⟨rfl, trace_det_bad (c := Config.init (.bad none (fun _ => false) false)) trivial ht ht'⟩
  · exfalso
    have h₁ := ((badLang u).1 none _ (fun _ => none) (fun _ => rfl)).mp hu
    obtain ⟨v, hv, h, -⟩ :=
      ((goodLang u).1 none qb' (fun _ => none)).mp hu'
    exact h₁ ⟨v, hv, h⟩
  · exfalso
    have h₁ := ((badLang u).1 none _ (fun _ => none) (fun _ => rfl)).mp hu'
    obtain ⟨v, hv, h, -⟩ :=
      ((goodLang u).1 none qb (fun _ => none)).mp hu
    exact h₁ ⟨v, hv, h⟩
  · obtain ⟨v, rfl, htB, haccB⟩ :=
      goodTrace_spec u none qb _ cs qb ht hacc
    obtain ⟨v', hv', htB', haccB'⟩ :=
      goodTrace_spec _ none qb' _ cs' qb ht' hacc'
    obtain rfl := enc_injective hv'
    obtain ⟨rfl, hproj⟩ := hB.trace_eq hqb hqb' htB htB' haccB haccB'
    exact ⟨rfl, goodTrace_det _ none qb _ cs cs' qb ht ht' hproj⟩

end Semantics

/-! ### Theorem 4 relative to a universality procedure -/

/-- A procedure deciding universality of unambiguous register automata over the equality atoms `ℕ`,
on finite descriptions whose label alphabet and control states are finite with decidable equality.
Only its answers on unambiguous automata are specified. -/
structure UniversalityDecider where
  /-- The procedure. -/
  run : ∀ {S Q : Type} [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q] {r : ℕ},
    ListDesc eqSig S Q r → Bool
  /-- Correctness on unambiguous automata. -/
  run_iff : ∀ {S Q : Type} [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q] {r : ℕ}
    (D : ListDesc eqSig S Q r), (D.toRA (eqStructure ℕ)).IsUnambiguous →
      (run D = true ↔ (D.toRA (eqStructure ℕ)).language = Set.univ)

section Deciders

variable {S QA QB : Type} [DecidableEq S] [Fintype QA] [DecidableEq QA] [Fintype QB]
  [DecidableEq QB] {rA rB : ℕ}

omit [Fintype QA] in
/-- Apply the supplied universality test to `reduce A B`. When `B` is unambiguous, the result
decides whether `L(A) ⊆ L(B)`. -/
def containmentDecider (U : UniversalityDecider) (A : ListDesc eqSig S QA rA)
    (B : ListDesc eqSig S QB rB) : Bool :=
  U.run (reduce A B)

/-- Return the conjunction of the two directed containment tests. When both automata are
unambiguous, it decides whether their languages are equal. -/
def equivalenceDecider (U : UniversalityDecider) (A : ListDesc eqSig S QA rA)
    (B : ListDesc eqSig S QB rB) : Bool :=
  containmentDecider U A B && containmentDecider U B A

omit [Fintype QA] in
/-- **Containment is decidable when the right-hand automaton is unambiguous.** For any `A` and
unambiguous `B`, `containmentDecider` returns true exactly when `L(A) ⊆ L(B)`. The test uses the
supplied universality procedure for unambiguous automata.

Source: Barloy and Clemente, *Bidimensional Linear Recursive Sequences and Universality of
Unambiguous Register Automata*, STACS 2021, Theorem 2 (containment, without guessing). -/
theorem containmentDecider_correct (U : UniversalityDecider) (A : ListDesc eqSig S QA rA)
    (B : ListDesc eqSig S QB rB) (hB : (B.toRA (eqStructure ℕ)).IsUnambiguous) :
    containmentDecider U A B = true ↔
      (A.toRA (eqStructure ℕ)).language ≤ (B.toRA (eqStructure ℕ)).language :=
  (U.run_iff _ (reduce_isUnambiguous hB)).trans reduce_universal_iff

/-- **Language equality is decidable for two unambiguous register automata.** For unambiguous `A`
and `B`, `equivalenceDecider` returns true exactly when `L(A) = L(B)`. The test uses the supplied
universality procedure for unambiguous automata.

Source: Klin, Lasota and Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
Deterministic, for Data Languages*, FoSSaCS 2021, §7, Theorem 4. -/
theorem equivalenceDecider_correct (U : UniversalityDecider) (A : ListDesc eqSig S QA rA)
    (B : ListDesc eqSig S QB rB) (hA : (A.toRA (eqStructure ℕ)).IsUnambiguous)
    (hB : (B.toRA (eqStructure ℕ)).IsUnambiguous) :
    equivalenceDecider U A B = true ↔
      (A.toRA (eqStructure ℕ)).language = (B.toRA (eqStructure ℕ)).language := by
  rw [equivalenceDecider, Bool.and_eq_true, containmentDecider_correct U A B hB,
    containmentDecider_correct U B A hA, le_antisymm_iff]

omit [Fintype QA] in
/-- Language containment for an unambiguous right-hand side is decidable, given a universality
procedure for URA. -/
def decidableLanguageLe (U : UniversalityDecider) (A : ListDesc eqSig S QA rA)
    (B : ListDesc eqSig S QB rB) (hB : (B.toRA (eqStructure ℕ)).IsUnambiguous) :
    Decidable ((A.toRA (eqStructure ℕ)).language ≤ (B.toRA (eqStructure ℕ)).language) :=
  decidable_of_iff _ (containmentDecider_correct U A B hB)

/-- Language equality of unambiguous register automata is decidable, given a universality
procedure for URA. -/
def decidableLanguageEq (U : UniversalityDecider) (A : ListDesc eqSig S QA rA)
    (B : ListDesc eqSig S QB rB) (hA : (A.toRA (eqStructure ℕ)).IsUnambiguous)
    (hB : (B.toRA (eqStructure ℕ)).IsUnambiguous) :
    Decidable ((A.toRA (eqStructure ℕ)).language = (B.toRA (eqStructure ℕ)).language) :=
  decidable_of_iff _ (equivalenceDecider_correct U A B hA hB)

end Deciders

end InclusionReduction

end Cslib.Automata.Register
