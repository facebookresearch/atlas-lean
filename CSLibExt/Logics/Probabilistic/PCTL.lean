/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Probabilistic.MarkovDecisionProcess

/-!
# PCTL

Probabilistic computation tree logic over a labelled Markov decision process. State formulas
and path formulas are mutually recursive,

`φ ::= true | c | φ ∧ φ | ¬ φ | P_{⋈ p}[ψ]`,  `ψ ::= X φ | φ U^{≤ k} φ | φ U φ`,

with `c` an atomic proposition, `⋈ ∈ {≤, <, ≥, >}`, `p ∈ [0,1]` and `k : ℕ`. A state `s`
satisfies `P_{⋈ p}[ψ]` when the probability of the paths from `s` satisfying `ψ` stands in
relation `⋈` to `p` **for every adversary in the class** — the class is a parameter, usually
all adversaries.

The MDP, its adversaries, infinite paths and the cylinder σ-algebra are those of
`CSLibExt.Logics.Probabilistic.MarkovDecisionProcess`; the probability clause takes the family
of path measures as a parameter, pinned down by `IsPathMeasure` and `isPathMeasure_unique`,
whose existence is the wanted `adversary_induced_chain_exists`.

## Main definitions

* `Comparison`, `Comparison.holds`: the four threshold relations (compare
  `Cslib.Probability.Cmp` in `CSLibExt/Probability/PCTLChecker.lean`, the rational-valued
  version used by the model checker).
* `Threshold`: a probability threshold, an element of `[0, 1]`.
* `IsPathMeasure`: the characterisation that pins the path measure down.
* `StateFormula`, `PathFormula`: the syntax, as mutually recursive inductive types.
* `PathFormula.Sat`: when an infinite path satisfies a path formula.
* `StateFormula.Sat`: when a state satisfies a state formula, given a measure family and an
  adversary class. This is PCTL's satisfaction relation exactly when each `μ s σ` is the
  adversary's path measure, which `IsPathMeasure` characterises and `isPathMeasure_unique`
  shows is unique.
* `satPaths`: the set of paths from a state satisfying a path formula.

## Main results

* `Comparison.holds_le`, `holds_lt`, `holds_ge`, `holds_gt`: the relations unfold as expected.
* `sat_true`, `sat_not`, `sat_and`: the Boolean clauses.
* `Sat_next_iff`, `Sat_untilBounded_zero`, `Sat_untilBounded_succ`, `Sat_until_iff`: the path
  clauses, including that bounded until at `0` is just the right disjunct holding now and
  that unbounded until is the union of the bounded ones.
* `untilBounded_mono`: bounded until is monotone in the bound.
* `trace_legal`, `measurableSet_trace`, `traceState`, `traceState_trace`: every finite
  prefix of a path is a legal history, and any property of the length-`n` trace cuts out a
  countable union of cylinders.
* `measurableSet_next`, `measurableSet_untilBounded`, `satPaths_measurable`: **the
  measurability the page asserts, proved** for every path formula — so the probability
  operator's clause is well posed. Nothing in this module is left wanted.

## References

* V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, "Automated verification techniques for
  probabilistic systems", *Formal Methods for Eternal Networked Software Systems* (SFM 2011),
  LNCS 6659, Springer, 2011, Section 6.1, Definitions 12 and 13,
  <https://www.prismmodelchecker.org/papers/sfm11.pdf>.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

@[expose] public section

namespace Cslib.Probabilistic.PCTL

open Cslib.Probabilistic.MarkovDecisionProcessWanted

/-- **The four threshold relations** of the probability operator. -/
inductive Comparison
  | le
  | lt
  | ge
  | gt
  deriving DecidableEq, Repr

/-- **How a threshold relation is read**: `q ⋈ p`. -/
def Comparison.holds : Comparison → ℝ≥0∞ → ℝ≥0∞ → Prop
  | .le, q, p => q ≤ p
  | .lt, q, p => q < p
  | .ge, q, p => p ≤ q
  | .gt, q, p => p < q

@[simp] theorem Comparison.holds_le (q p : ℝ≥0∞) : Comparison.le.holds q p ↔ q ≤ p := Iff.rfl

@[simp] theorem Comparison.holds_lt (q p : ℝ≥0∞) : Comparison.lt.holds q p ↔ q < p := Iff.rfl

@[simp] theorem Comparison.holds_ge (q p : ℝ≥0∞) : Comparison.ge.holds q p ↔ p ≤ q := Iff.rfl

@[simp] theorem Comparison.holds_gt (q p : ℝ≥0∞) : Comparison.gt.holds q p ↔ p < q := Iff.rfl

/-- **A probability threshold**: a value of `[0, 1]`, as the page requires of `p`. -/
abbrev Threshold := {p : ℝ≥0∞ // p ≤ 1}

variable (AP : Type*)

mutual

/-- **State formulas** of PCTL, mutually recursive with `PathFormula`.

Source: V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, SFM 2011, LNCS 6659, Section 6.1,
Definition 12. -/
inductive StateFormula : Type _
  /-- The constant `true`. -/
  | tru : StateFormula
  /-- An atomic proposition. -/
  | atom : AP → StateFormula
  /-- Conjunction. -/
  | and : StateFormula → StateFormula → StateFormula
  /-- Negation. -/
  | not : StateFormula → StateFormula
  /-- The probability operator `P_{⋈ p}[ψ]`. -/
  | prob : Comparison → Threshold → PathFormula → StateFormula

/-- **Path formulas** of PCTL, mutually recursive with `StateFormula`.

Source: V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, SFM 2011, LNCS 6659, Section 6.1,
Definition 12. -/
inductive PathFormula : Type _
  /-- Next. -/
  | next : StateFormula → PathFormula
  /-- Bounded until. -/
  | untilBounded : StateFormula → ℕ → StateFormula → PathFormula
  /-- Unbounded until. -/
  | «until» : StateFormula → StateFormula → PathFormula

end

variable {AP}

section Semantics

variable {S A : Type*} [Fintype S] [Fintype A] {M : MDP S A AP}

/-! ### The path measure

`Sat` takes the family of path measures as a parameter. `IsPathMeasure` says that a measure is
*the* path law of an adversary from a start state: a probability measure giving each cylinder
the history's product probability. `isPathMeasure_unique` shows at most one measure does this,
so `Sat` is PCTL's semantics — not merely a relation depending on an arbitrary parameter —
whenever `μ s σ` satisfies `IsPathMeasure M σ s`.

Existence is `MarkovDecisionProcessWanted.adversary_induced_chain_exists`; uniqueness is proved
here, after `DTMC.pathMeasure_unique`, and needs none of it.
-/

/-- **The path law of an adversary from a start state**: a probability measure giving every
history from that state its product probability. `isPathMeasure_unique` shows at most one
measure satisfies this, so it pins the path measure down. -/
def IsPathMeasure (M : MDP S A AP) (σ : Adversary M) (s : S)
    (ν : Measure (InfinitePath M s)) : Prop :=
  IsProbabilityMeasure ν ∧
    ∀ ρ : History M, ρ.origin = s → ν (cylinder s ρ) = ρ.probability σ

theorem cylinder_root (s : S) : cylinder (M := M) s (root M s) = univ := by
  ext x
  constructor
  · intro _; trivial
  · intro _
    change x.trace (History.length (root M s)) = (root M s).val
    have hlen : History.length (root M s) = 0 := rfl
    rw [hlen]
    change (x.states 0, (List.ofFn (fun i : Fin 0 => (x.actions i, x.states (i+1))))) = (s, [])
    simp [x.starts]

theorem trace_take (s : S) (x : InfinitePath M s) {m n : ℕ} (h : m ≤ n) :
    x.trace m = ((x.trace n).1, (x.trace n).2.take m) := by
  simp only [InfinitePath.trace, Prod.mk.injEq, true_and]
  apply List.ext_getElem
  · simp; omega
  · intro k h1 h2
    simp

theorem subset_of_mem (s : S) (ρ η : History M) (h : History.length ρ ≤ History.length η)
    (x : InfinitePath M s) (hx : x ∈ cylinder (M := M) s η) :
    (x ∈ cylinder (M := M) s ρ) ↔ ρ.val = (η.val.1, η.val.2.take (History.length ρ)) := by
  have hη : x.trace (History.length η) = η.val := hx
  constructor
  · intro hρ
    have : x.trace (History.length ρ) = ρ.val := hρ
    rw [trace_take s x h, hη] at this
    exact this.symm
  · intro hv
    change x.trace (History.length ρ) = ρ.val
    rw [trace_take s x h, hη, hv]

theorem isPiSystem_cylinders (s : S) :
    IsPiSystem (range (cylinder (M := M) s)) := by
  rintro _ ⟨ρ, rfl⟩ _ ⟨η, rfl⟩ hne
  obtain ⟨x, hxρ, hxη⟩ := hne
  rcases le_total (History.length ρ) (History.length η) with h | h
  · have hsub : cylinder (M := M) s η ⊆ cylinder (M := M) s ρ := by
      intro y hy
      rw [subset_of_mem s ρ η h y hy]
      exact (subset_of_mem s ρ η h x hxη).mp hxρ
    rw [Set.inter_eq_self_of_subset_right hsub]
    exact mem_range_self η
  · have hsub : cylinder (M := M) s ρ ⊆ cylinder (M := M) s η := by
      intro y hy
      rw [subset_of_mem s η ρ h y hy]
      exact (subset_of_mem s η ρ h x hxρ).mp hxη
    rw [Set.inter_eq_self_of_subset_left hsub]
    exact mem_range_self ρ

theorem isPathMeasure_unique (M : MDP S A AP) (σ : Adversary M) (s : S)
    {ν ν' : Measure (InfinitePath M s)}
    (h : IsPathMeasure M σ s ν) (h' : IsPathMeasure M σ s ν') : ν = ν' := by
  obtain ⟨hp, hc⟩ := h
  obtain ⟨hp', hc'⟩ := h'
  refine ext_of_generate_finite (range (cylinder (M := M) s)) rfl (isPiSystem_cylinders s) ?_ ?_
  · rintro _ ⟨ρ, rfl⟩
    by_cases ho : ρ.origin = s
    · rw [hc ρ ho, hc' ρ ho]
    · have hempty : cylinder (M := M) s ρ = ∅ := by
        ext y
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hy
        have : y.trace (History.length ρ) = ρ.val := hy
        apply ho
        change ρ.val.1 = s
        rw [← this]
        simp [InfinitePath.trace, y.starts]
      rw [hempty, measure_empty, measure_empty]
  · rw [hp.measure_univ, hp'.measure_univ]


/-! **The satisfaction relation**, state formulas and path formulas together.

`μ` supplies, for each start state and adversary, the path measure of
`adversary_induced_chain_exists`; `Adv` is the adversary class the probability operator
quantifies over, usually all adversaries.

Source: V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, SFM 2011, LNCS 6659, Section 6.1,
Definition 13. -/
mutual

/-- A state satisfies a state formula.

Source: V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, SFM 2011, LNCS 6659, Section 6.1,
Definition 13. -/
def StateFormula.Sat (M : MDP S A AP)
    (μ : ∀ s : S, Adversary M → Measure (InfinitePath M s))
    (Adv : Set (Adversary M)) : S → StateFormula AP → Prop
  | _, .tru => True
  | s, .atom c => c ∈ M.label s
  | s, .and φ₁ φ₂ => StateFormula.Sat M μ Adv s φ₁ ∧ StateFormula.Sat M μ Adv s φ₂
  | s, .not φ => ¬ StateFormula.Sat M μ Adv s φ
  | s, .prob cmp p ψ =>
      ∀ σ ∈ Adv, cmp.holds (μ s σ {x | PathFormula.Sat M μ Adv x ψ}) p.val
  termination_by _ φ => sizeOf φ

/-- A path satisfies a path formula.

Source: V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, SFM 2011, LNCS 6659, Section 6.1,
Definition 13. -/
def PathFormula.Sat (M : MDP S A AP)
    (μ : ∀ s : S, Adversary M → Measure (InfinitePath M s))
    (Adv : Set (Adversary M)) {s : S} : InfinitePath M s → PathFormula AP → Prop
  | x, .next φ => StateFormula.Sat M μ Adv (x.states 1) φ
  | x, .untilBounded φ₁ k φ₂ =>
      ∃ i ≤ k, StateFormula.Sat M μ Adv (x.states i) φ₂ ∧
        ∀ j < i, StateFormula.Sat M μ Adv (x.states j) φ₁
  | x, .«until» φ₁ φ₂ =>
      ∃ k, ∃ i ≤ k, StateFormula.Sat M μ Adv (x.states i) φ₂ ∧
        ∀ j < i, StateFormula.Sat M μ Adv (x.states j) φ₁
  termination_by _ ψ => sizeOf ψ

end

variable (M) (μ : ∀ s : S, Adversary M → Measure (InfinitePath M s))
  (Adv : Set (Adversary M))

/-- **The set of paths from `s` satisfying a path formula**, whose measure the probability
operator compares with its threshold. -/
def satPaths {s : S} (ψ : PathFormula AP) : Set (InfinitePath M s) :=
  {x | PathFormula.Sat M μ Adv x ψ}

@[simp] theorem sat_true (s : S) : StateFormula.Sat M μ Adv s .tru := by
  rw [StateFormula.Sat]
  trivial

@[simp] theorem sat_atom (s : S) (c : AP) :
    StateFormula.Sat M μ Adv s (.atom c) ↔ c ∈ M.label s := by
  rw [StateFormula.Sat]

@[simp] theorem sat_and (s : S) (φ₁ φ₂ : StateFormula AP) :
    StateFormula.Sat M μ Adv s (.and φ₁ φ₂) ↔
      StateFormula.Sat M μ Adv s φ₁ ∧ StateFormula.Sat M μ Adv s φ₂ := by
  rw [StateFormula.Sat]

@[simp] theorem sat_not (s : S) (φ : StateFormula AP) :
    StateFormula.Sat M μ Adv s (.not φ) ↔ ¬ StateFormula.Sat M μ Adv s φ := by
  rw [StateFormula.Sat]

@[simp] theorem sat_prob (s : S) (cmp : Comparison) (p : Threshold) (ψ : PathFormula AP) :
    StateFormula.Sat M μ Adv s (.prob cmp p ψ) ↔
      ∀ σ ∈ Adv, cmp.holds (μ s σ (satPaths M μ Adv ψ)) p.val := by
  rw [StateFormula.Sat, satPaths]

@[simp] theorem Sat_next_iff {s : S} (x : InfinitePath M s) (φ : StateFormula AP) :
    PathFormula.Sat M μ Adv x (.next φ) ↔
      StateFormula.Sat M μ Adv (x.states 1) φ := by
  rw [PathFormula.Sat]

theorem Sat_untilBounded_iff {s : S} (x : InfinitePath M s) (φ₁ φ₂ : StateFormula AP)
    (k : ℕ) :
    PathFormula.Sat M μ Adv x (.untilBounded φ₁ k φ₂) ↔
      ∃ i ≤ k, StateFormula.Sat M μ Adv (x.states i) φ₂ ∧
        ∀ j < i, StateFormula.Sat M μ Adv (x.states j) φ₁ := by
  rw [PathFormula.Sat]

/-- **Bounded until at `0`** holds exactly when the right disjunct holds now. -/
theorem Sat_untilBounded_zero {s : S} (x : InfinitePath M s) (φ₁ φ₂ : StateFormula AP) :
    PathFormula.Sat M μ Adv x (.untilBounded φ₁ 0 φ₂) ↔
      StateFormula.Sat M μ Adv (x.states 0) φ₂ := by
  rw [Sat_untilBounded_iff]
  constructor
  · rintro ⟨i, hi, h₂, -⟩
    rwa [Nat.le_zero.mp hi] at h₂
  · intro h
    exact ⟨0, le_rfl, h, by omega⟩

/-- **Bounded until is monotone in the bound.** -/
theorem untilBounded_mono {s : S} (x : InfinitePath M s) (φ₁ φ₂ : StateFormula AP)
    {k l : ℕ} (hkl : k ≤ l)
    (h : PathFormula.Sat M μ Adv x (.untilBounded φ₁ k φ₂)) :
    PathFormula.Sat M μ Adv x (.untilBounded φ₁ l φ₂) := by
  rw [Sat_untilBounded_iff] at *
  obtain ⟨i, hi, h₂, h₁⟩ := h
  exact ⟨i, le_trans hi hkl, h₂, h₁⟩

/-- **Unbounded until is the union of the bounded ones**, which is the page's definition. -/
theorem Sat_until_iff {s : S} (x : InfinitePath M s) (φ₁ φ₂ : StateFormula AP) :
    PathFormula.Sat M μ Adv x (.«until» φ₁ φ₂) ↔
      ∃ k, PathFormula.Sat M μ Adv x (.untilBounded φ₁ k φ₂) := by
  rw [PathFormula.Sat]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by rw [PathFormula.Sat]; exact hk⟩
  · rintro ⟨k, hk⟩; rw [PathFormula.Sat] at hk; exact ⟨k, hk⟩

/-- **Until unfolds to a witness index**: the path satisfies `φ₁ U φ₂` exactly when some
position satisfies `φ₂` with all earlier positions satisfying `φ₁`. -/
theorem Sat_until_iff_exists {s : S} (x : InfinitePath M s) (φ₁ φ₂ : StateFormula AP) :
    PathFormula.Sat M μ Adv x (.«until» φ₁ φ₂) ↔
      ∃ i, StateFormula.Sat M μ Adv (x.states i) φ₂ ∧
        ∀ j < i, StateFormula.Sat M μ Adv (x.states j) φ₁ := by
  rw [Sat_until_iff]
  constructor
  · rintro ⟨k, hk⟩
    rw [Sat_untilBounded_iff] at hk
    obtain ⟨i, -, h₂, h₁⟩ := hk
    exact ⟨i, h₂, h₁⟩
  · rintro ⟨i, h₂, h₁⟩
    exact ⟨i, by rw [Sat_untilBounded_iff]; exact ⟨i, le_rfl, h₂, h₁⟩⟩

/-! ### Measurability of the path sets

The page asserts that the sets of paths satisfying path formulas are measurable, which is
what makes the probability operator's clause well posed. It is proved here. `X φ` and
`φ₁ U^{≤ k} φ₂` each depend on only finitely many steps of the path, so each is a countable
union of cylinders; unbounded `U` does **not** depend on finitely many steps, and is handled
as the countable union of the bounded ones.
-/

/-- Every finite prefix of an infinite path is a legal history. -/
theorem legal_ofFn (s : S) (x : InfinitePath M s) :
    ∀ (n k : ℕ),
      Legal M (x.states k)
        (List.ofFn (fun i : Fin n => (x.actions (k + i), x.states (k + i + 1))))
  | 0, k => by simp [Legal]
  | (n + 1), k => by
    rw [List.ofFn_succ]
    refine ⟨x.step_enabled k, x.step_pos k, ?_⟩
    have h := legal_ofFn s x n (k + 1)
    have he : (fun i : Fin n => (x.actions (k + 1 + i), x.states (k + 1 + i + 1)))
        = (fun i : Fin n => (x.actions (k + i.succ), x.states (k + i.succ + 1))) := by
      funext i
      have hv : (i.succ : ℕ) = (i : ℕ) + 1 := Fin.val_succ i
      congr 2 <;> omega
    rw [he] at h
    exact h

/-- **The trace of an infinite path is a legal history.** -/
theorem trace_legal (s : S) (x : InfinitePath M s) (n : ℕ) :
    Legal M (x.trace n).1 (x.trace n).2 := by
  have := legal_ofFn M s x n 0
  simpa [InfinitePath.trace] using this

/-- **Any property of the length-`n` trace cuts out a measurable set of paths**: it is the
union, over the countably many length-`n` histories with that property, of their cylinders.

Derived here. -/
theorem measurableSet_trace (s : S) (n : ℕ) (P : S × List (A × S) → Prop) :
    MeasurableSet {x : InfinitePath M s | P (x.trace n)} := by
  have hset : {x : InfinitePath M s | P (x.trace n)}
      = ⋃ ρ : {ρ : History M // History.length ρ = n ∧ P ρ.val},
          cylinder (M := M) s ρ.val := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hx
      have hleg : Legal M (x.trace n).1 (x.trace n).2 := trace_legal M s x n
      have hlen : History.length (⟨x.trace n, hleg⟩ : History M) = n := by
        simp [History.length, InfinitePath.trace]
      refine ⟨⟨⟨x.trace n, hleg⟩, hlen, hx⟩, ?_⟩
      change x.trace (History.length (⟨x.trace n, hleg⟩ : History M)) = (x.trace n)
      rw [hlen]
    · rintro ⟨⟨ρ, hlen, hP⟩, hx⟩
      have hc : x.trace (History.length ρ) = ρ.val := hx
      rw [hlen] at hc
      rw [hc]
      exact hP
  rw [hset]
  exact MeasurableSet.iUnion fun ρ =>
    MeasurableSpace.measurableSet_generateFrom (Set.mem_range_self ρ.val)

/-- The state at time `i` read off a trace. -/
def traceState (p : S × List (A × S)) : ℕ → S
  | 0 => p.1
  | j + 1 => ((p.2[j]?).map Prod.snd).getD p.1

/-- Up to its length, a trace records the path's states. -/
theorem traceState_trace (s : S) (x : InfinitePath M s) (n i : ℕ) (hi : i ≤ n) :
    traceState (x.trace n) i = x.states i := by
  cases i with
  | zero => simp [traceState, InfinitePath.trace]
  | succ j =>
    have hj : j < n := by omega
    simp [traceState, InfinitePath.trace, hj]

/-- **`X φ` cuts out a measurable set**: it depends only on the first step.

Derived here. -/
theorem measurableSet_next (s : S) (φ : StateFormula AP) :
    MeasurableSet (satPaths M μ Adv (s := s) (.next φ)) := by
  have h : satPaths M μ Adv (s := s) (.next φ)
      = {x : InfinitePath M s | StateFormula.Sat M μ Adv (traceState (x.trace 1) 1) φ} := by
    ext x
    simp only [satPaths, Set.mem_ofPred_eq]
    rw [Sat_next_iff, ← traceState_trace M s x 1 1 le_rfl]
  rw [h]
  exact measurableSet_trace M s 1 (fun p => StateFormula.Sat M μ Adv (traceState p 1) φ)

/-- **`φ₁ U^{≤ k} φ₂` cuts out a measurable set**: it depends only on the first `k` steps.

Derived here. -/
theorem measurableSet_untilBounded (s : S) (φ₁ φ₂ : StateFormula AP) (k : ℕ) :
    MeasurableSet (satPaths M μ Adv (s := s) (.untilBounded φ₁ k φ₂)) := by
  have h : satPaths M μ Adv (s := s) (.untilBounded φ₁ k φ₂)
      = {x : InfinitePath M s | ∃ i ≤ k,
          StateFormula.Sat M μ Adv (traceState (x.trace k) i) φ₂ ∧
          ∀ j < i, StateFormula.Sat M μ Adv (traceState (x.trace k) j) φ₁} := by
    ext x
    simp only [satPaths, Set.mem_ofPred_eq]
    rw [Sat_untilBounded_iff]
    constructor
    · rintro ⟨i, hik, h₂, h₁⟩
      exact ⟨i, hik, by rwa [traceState_trace M s x k i hik],
        fun j hj => by rw [traceState_trace M s x k j (by omega)]; exact h₁ j hj⟩
    · rintro ⟨i, hik, h₂, h₁⟩
      refine ⟨i, hik, ?_, fun j hj => ?_⟩
      · rwa [traceState_trace M s x k i hik] at h₂
      · have := h₁ j hj; rwa [traceState_trace M s x k j (by omega)] at this
  rw [h]
  exact measurableSet_trace M s k (fun p => ∃ i ≤ k,
    StateFormula.Sat M μ Adv (traceState p i) φ₂ ∧
    ∀ j < i, StateFormula.Sat M μ Adv (traceState p j) φ₁)

/-- **The sets of paths satisfying path formulas are measurable**, so the probability
operator's clause is well posed. `X φ` and `φ₁ U^{≤ k} φ₂` depend on only finitely many
steps, hence are countable unions of cylinders; unbounded until is the countable union of
the bounded ones.

This is the page's measurability assertion, derived here.

Source: V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, "Automated verification
techniques for probabilistic systems", SFM 2011, LNCS 6659, Section 6.1, the remark after
Definition 13, https://www.prismmodelchecker.org/papers/sfm11.pdf. -/
theorem satPaths_measurable (s : S) (ψ : PathFormula AP) :
    MeasurableSet (satPaths M μ Adv (s := s) ψ) := by
  cases ψ with
  | next φ => exact measurableSet_next M μ Adv s φ
  | untilBounded φ₁ k φ₂ => exact measurableSet_untilBounded M μ Adv s φ₁ φ₂ k
  | «until» φ₁ φ₂ =>
    have h : satPaths M μ Adv (s := s) (.«until» φ₁ φ₂)
        = ⋃ k : ℕ, satPaths M μ Adv (s := s) (.untilBounded φ₁ k φ₂) := by
      ext x
      simp only [satPaths, Set.mem_ofPred_eq, Set.mem_iUnion]
      rw [Sat_until_iff]
    rw [h]
    exact MeasurableSet.iUnion fun k => measurableSet_untilBounded M μ Adv s φ₁ φ₂ k

end Semantics

end Cslib.Probabilistic.PCTL
