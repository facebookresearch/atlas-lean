/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith

/-!
# Delta-weakening of bounded real formulas

A bounded existential formula asks for a point in a rational box satisfying a positive
Boolean formula. Its atoms compare real terms with zero. Weakening relaxes the atomic
comparisons without changing the box or the Boolean structure. An exact solution is
still a solution after weakening by a nonnegative tolerance, and increasing the
weakening preserves satisfaction.

The two answers of the bounded delta-SMT problem have separate correctness conditions:
`unsat` asserts that the original formula has no solution, and `deltaSat` asserts that
the weakened formula has a solution. Both can be correct. The definitions use an
arbitrary total real-valued interpretation of terms; they do not implement a decision
procedure or assert computability for those interpretations.

## References

* S. Gao, J. Avigad and E. M. Clarke, *δ-Complete Decision Procedures for Satisfiability
  over the Reals*, IJCAR 2012, LNAI 7364, pp. 286–300, Definition 2.5, Lemma 2.1,
  Definitions 3.1–3.2 and Proposition 3.1. <https://www.cs.cmu.edu/~sicung/papers/cade2012.pdf>
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Numerical.DeltaWeakening

open Set

/-- **Atomic comparisons with zero.** A real term is compared with zero using `>`, `≥`,
or `=`. Positive formulas combine these relations with conjunction and disjunction. -/
inductive Comparison where
  | positive
  | nonnegative
  | equalZero

/-- **Atomic comparison at tolerance `δ`.** Interpret `t > 0` as `-δ < t`,
`t ≥ 0` as `-δ ≤ t`, and `t = 0` as `|t| ≤ δ`. For `0 ≤ δ` these relax the
original comparisons, with equality to the original predicates at `δ = 0`.
For `δ < 0`, the inequalities are strengthened and the equality atom is false. -/
def Comparison.Holds (c : Comparison) (δ t : ℝ) : Prop :=
  match c with
  | .positive => -δ < t
  | .nonnegative => -δ ≤ t
  | .equalZero => |t| ≤ δ

/-- **Zero weakening of an equality atom.** The equality atom with weakening zero
holds at the real value `t` exactly when `t = 0`. -/
theorem equalZero_holds_zero_iff (t : ℝ) : Comparison.equalZero.Holds 0 t ↔ t = 0 := by
  simp [Comparison.Holds, abs_nonpos_iff]

/-- **Monotonicity of an atomic weakening.** If an atom holds with weakening `δ`,
then it also holds with any weakening `ε ≥ δ`. -/
theorem Comparison.holds_mono (c : Comparison) {δ ε t : ℝ} (h : δ ≤ ε) :
    c.Holds δ t → c.Holds ε t := by
  cases c with
  | positive => exact fun ht => (neg_le_neg h).trans_lt ht
  | nonnegative => exact fun ht => (neg_le_neg h).trans ht
  | equalZero => exact fun ht => ht.trans h

/-- **Positive Boolean formula over real terms.** A formula over a type `Term` of
term symbols has comparison atoms, conjunction and disjunction, with no negations. -/
inductive PositiveFormula (Term : Type*) where
  | atom (c : Comparison) (t : Term)
  | conj (left right : PositiveFormula Term)
  | disj (left right : PositiveFormula Term)

/-- **Realization with delta-weakening.** Under the real term evaluation `value`,
weaken each atomic comparison by `δ`, leave conjunction as conjunction and leave
disjunction as disjunction. At `δ = 0` this realizes the unweakened formula. -/
def PositiveFormula.Holds {Term : Type*} (value : Term → ℝ) (δ : ℝ) :
    PositiveFormula Term → Prop
  | .atom c t => c.Holds δ (value t)
  | .conj l r => Holds value δ l ∧ Holds value δ r
  | .disj l r => Holds value δ l ∨ Holds value δ r

/-- **Monotonicity of formula weakening.** For a fixed evaluation of all terms,
a positive formula realized with weakening `δ` is realized with any `ε ≥ δ`. -/
theorem PositiveFormula.holds_mono {Term : Type*} (f : PositiveFormula Term)
    (value : Term → ℝ) {δ ε : ℝ} (h : δ ≤ ε) : f.Holds value δ → f.Holds value ε := by
  induction f with
  | atom c t => exact c.holds_mono h
  | conj l r hl hr => exact fun hf => ⟨hl hf.1, hr hf.2⟩
  | disj l r hl hr => exact fun hf => hf.elim (Or.inl ∘ hl) (Or.inr ∘ hr)

/-- **Rational box.** The `n` variables of a bounded real formula have rational
lower and upper endpoints. The box is empty if the endpoints of a coordinate
are reversed. -/
structure RationalBox (n : ℕ) where
  /-- The rational lower endpoints of the closed coordinate intervals. -/
  lower : Fin n → ℚ
  /-- The rational upper endpoints of the closed coordinate intervals. -/
  upper : Fin n → ℚ

/-- **Membership in a rational box.** A real point `x` belongs to the box if
`lower i ≤ x i ≤ upper i` in each coordinate, with rational endpoints cast to reals. -/
def RationalBox.Contains {n : ℕ} (box : RationalBox n) (x : Fin n → ℝ) : Prop :=
  ∀ i, x i ∈ Icc (box.lower i : ℝ) (box.upper i : ℝ)

/-- **Bounded satisfiability at tolerance `δ`.** Some point of the given rational box
must realize the formula at `δ`, with term values supplied by `eval` at that point.
The box is unchanged for every `δ`: positive tolerances relax the comparisons, zero
uses the original comparisons, and negative tolerances strengthen them. -/
def PositiveFormula.SatisfiableAt {n : ℕ} {Term : Type*} (f : PositiveFormula Term)
    (box : RationalBox n) (eval : (Fin n → ℝ) → Term → ℝ) (δ : ℝ) : Prop :=
  ∃ x, box.Contains x ∧ f.Holds (eval x) δ

/-- **Satisfiability of a bounded real formula.** Some point of the rational box
realizes the positive formula with the original, unweakened comparisons. -/
def PositiveFormula.Satisfiable {n : ℕ} {Term : Type*} (f : PositiveFormula Term)
    (box : RationalBox n) (eval : (Fin n → ℝ) → Term → ℝ) : Prop :=
  f.SatisfiableAt box eval 0

/-- **Monotonicity of bounded satisfiability.** If `δ ≤ ε`, a satisfying point
at weakening `δ` is still a satisfying point at weakening `ε` in the same box. -/
theorem PositiveFormula.satisfiableAt_mono {n : ℕ} {Term : Type*} (f : PositiveFormula Term)
    {box : RationalBox n} {eval : (Fin n → ℝ) → Term → ℝ} {δ ε : ℝ} (h : δ ≤ ε) :
    f.SatisfiableAt box eval δ → f.SatisfiableAt box eval ε := by
  rintro ⟨x, hx, hf⟩
  exact ⟨x, hx, f.holds_mono (eval x) h hf⟩

/-- **Exact satisfiability implies weakened satisfiability.** For a nonnegative
weakening `δ`, a solution of the original bounded positive formula is also a
solution of its weakening. This does not enlarge the variable box. -/
theorem PositiveFormula.satisfiableAt_of_satisfiable {n : ℕ} {Term : Type*}
    (f : PositiveFormula Term) {box : RationalBox n} {eval : (Fin n → ℝ) → Term → ℝ}
    {δ : ℝ} (hδ : 0 ≤ δ) : f.Satisfiable box eval → f.SatisfiableAt box eval δ :=
  f.satisfiableAt_mono hδ

/-- **Answers of the bounded delta-SMT problem.** `unsat` claims the original
formula is unsatisfiable; `deltaSat` claims that the weakened formula is satisfiable. -/
inductive Answer where
  | unsat
  | deltaSat

/-- **Correctness of a bounded delta-SMT answer.** `unsat` is correct precisely
when the original bounded formula has no solution, regardless of `δ`. `deltaSat`
is correct precisely when the formula is satisfiable at tolerance `δ` in the same
box. The intended decision problem uses a positive rational `δ`; zero tests the
original comparisons, and a negative `δ` strengthens them. This predicate specifies
individual answers, not a decision procedure. -/
def Answer.Correct {n : ℕ} {Term : Type*} (a : Answer) (f : PositiveFormula Term)
    (box : RationalBox n) (eval : (Fin n → ℝ) → Term → ℝ) (δ : ℚ) : Prop :=
  match a with
  | .unsat => ¬ f.Satisfiable box eval
  | .deltaSat => f.SatisfiableAt box eval (δ : ℝ)

/-- **The overlap of the two correct answers.** Both answers are correct exactly
when the original bounded formula is unsatisfiable and the weakened formula is
satisfiable. In that case neither answer is forced by the specification. -/
theorem both_answers_correct_iff {n : ℕ} {Term : Type*} (f : PositiveFormula Term)
    (box : RationalBox n) (eval : (Fin n → ℝ) → Term → ℝ) (δ : ℚ) :
    Answer.unsat.Correct f box eval δ ∧ Answer.deltaSat.Correct f box eval δ ↔
      ¬ f.Satisfiable box eval ∧ f.SatisfiableAt box eval (δ : ℝ) := Iff.rfl

/-- **Closed slack for a weakened nonnegative comparison.** With a nonnegative
weakening `δ` and an upper bound `m` satisfying `0 ≤ m` and `t ≤ m`, the condition
`-δ ≤ t` is equivalent to a slack `s ∈ [0,m]` with `|t - s| ≤ δ`. -/
theorem nonnegative_holds_iff_exists_slack {δ t m : ℝ}
    (hδ : 0 ≤ δ) (hm : 0 ≤ m) (htm : t ≤ m) :
    Comparison.nonnegative.Holds δ t ↔ ∃ s ∈ Icc 0 m, |t - s| ≤ δ := by
  change -δ ≤ t ↔ ∃ s ∈ Icc 0 m, |t - s| ≤ δ
  constructor
  · intro ht
    refine ⟨max t 0, ⟨le_max_right _ _, max_le htm hm⟩, ?_⟩
    rcases le_total t 0 with h | h
    · rw [max_eq_right h, sub_zero, abs_le]
      exact ⟨ht, h.trans hδ⟩
    · simpa only [max_eq_left h, sub_self, abs_zero] using hδ
  · rintro ⟨s, hs, h⟩
    have ht := (abs_le.mp h).1
    have hn := hs.1
    linarith

/-- **Positive slack for a weakened strict comparison.** With a nonnegative
weakening `δ` and a positive upper bound `m` with `t ≤ m`, the condition `-δ < t`
is equivalent to a slack `s ∈ (0,m]` with `|t - s| ≤ δ`. Excluding zero from the
slack interval preserves strictness at the weakened boundary. -/
theorem positive_holds_iff_exists_slack {δ t m : ℝ}
    (hδ : 0 ≤ δ) (hm : 0 < m) (htm : t ≤ m) :
    Comparison.positive.Holds δ t ↔ ∃ s ∈ Ioc 0 m, |t - s| ≤ δ := by
  change -δ < t ↔ ∃ s ∈ Ioc 0 m, |t - s| ≤ δ
  constructor
  · intro ht
    by_cases hp : 0 < t
    · exact ⟨t, ⟨hp, htm⟩, by simpa only [sub_self, abs_zero] using hδ⟩
    let s := min m ((t + δ) / 2)
    have hs : 0 < s := lt_min hm (by linarith)
    have hu : s ≤ (t + δ) / 2 := min_le_right _ _
    refine ⟨s, ⟨hs, min_le_left _ _⟩, abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith
    · linarith [le_of_not_gt hp]
  · rintro ⟨s, hs, h⟩
    have ht := (abs_le.mp h).1
    have hp := hs.1
    linarith

end MathlibExt.Analysis.Numerical.DeltaWeakening
