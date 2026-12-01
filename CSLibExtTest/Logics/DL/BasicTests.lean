/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.DL.Basic
public import Mathlib.Tactic.NormNum.Basic

/-!
# dL discrete-semantics tests: bouncing ball

Tests of the discrete dL semantics over the bouncing-ball example
(arXiv:1910.11232, Example 1 / Fig. 1): the bounce controller `ctrl`, the loop
`bouncingBall`, and discriminating checks of sequencing, tests, quantifiers,
disjunction, term sums and products, rational constants, comparisons with
unequal sides, assignment and quantifier frames, nondeterministic assignment,
validity, the biconditional, and evolutions that read the system, the domain
and the endpoints.
-/

@[expose] public section

namespace CSLibExtTest.Logics.DL.Basic

open Cslib.DL

/-- **Bouncing-ball variables.** Position, velocity, restitution, gravity. -/
inductive BB | x | v | c | g deriving DecidableEq

/-- **Bounce controller.** If `x = 0`, flip velocity scaled by `c`; else skip. -/
def ctrl : Program BB :=
  .choice
    (.seq (.test (.eq (.var .x) (.const 0)))
      (.assign .v (.mul (.mul (.const (-1)) (.var .c)) (.var .v))))
    (.test (.not (.eq (.var .x) (.const 0))))

/-- **Bouncing ball.** The loop body sequences the free-fall equations with
domain `x ≥ 0` and the bounce controller. -/
def bouncingBall : Program BB :=
  .loop (.seq (.ode [(BB.x, .var .v),
    (BB.v, .mul (.const (-1)) (.var .g))] (.ge (.var .x) (.const 0)))
    ctrl)

/-- **Concrete witness state.** `x = 0`, `v = -2`, `c = 1`, `g = 0`. -/
def s0 : State BB
  | BB.x => 0
  | BB.v => -2
  | BB.c => 1
  | BB.g => 0

/-- **Empty evolution.** No ODE steps; boxes over a bare ODE hold vacuously
(a loop around an ODE still reaches its initial state in zero iterations). -/
def ev0 : Evolution BB := fun _ _ _ _ => False

/-- **Controller safety.** At `x = 0`, incoming `v ≤ 0` and `c ≥ 0` give
outgoing `v ≥ 0` (not preservation of `v ≥ 0` in general). -/
theorem ctrl_safe (ev : Evolution BB) :
    Valid ev (.imp (.and (.eq (.var BB.x) (.const 0))
      (.and (.ge (.const 0) (.var BB.v)) (.ge (.var BB.c) (.const 0))))
      (.box ctrl (.ge (.var BB.v) (.const 0)))) := by
  intro s hpre t ht
  simp only [Sat, Term.eval] at hpre
  simp at hpre
  obtain ⟨hx0, hv0, hc0⟩ := hpre
  simp only [ProgRel, ctrl] at ht
  rcases ht with ⟨u, ⟨rfl, _⟩, hassign⟩ | ⟨rfl, hneg⟩
  · simp only [Sat, Term.eval] at ⊢
    simp at ⊢
    rw [hassign]
    rw [Function.update_self]
    simp only [Term.eval]
    simp
    have h_eq2 : u BB.c * (-u BB.v) = -(u BB.c * u BB.v) :=
      mul_neg _ _
    have h_nonneg : (0 : ℝ) ≤ u BB.c * (-u BB.v) :=
      mul_nonneg hc0 (neg_nonneg.mpr hv0)
    rw [h_eq2] at h_nonneg
    exact neg_nonneg.mp h_nonneg
  · simp only [Sat, Term.eval] at hneg
    simp at hneg
    exact absurd hx0 hneg

/-- **Diamond witness.** From `s0`, `ctrl` can reach `v = 2`. -/
theorem dia_witness (ev : Evolution BB) :
    Sat ev (.dia ctrl (.eq (.var BB.v) (.const 2))) s0 := by
  have htest : Sat ev (.eq (.var BB.x) (.const 0)) s0 := by
    simp only [Sat, Term.eval, s0]
    norm_num
  have heval : Term.eval s0
      (.mul (.mul (.const (-1)) (.var BB.c)) (.var BB.v)) = 2 := by
    simp only [Term.eval, s0]
    norm_num
  have hpost : Sat ev (.eq (.var BB.v) (.const 2))
      (Function.update s0 BB.v 2) := by
    simp only [Sat, Term.eval]
    rw [Function.update_self]
    norm_num
  simp only [Sat, ProgRel, ctrl]
  exact ⟨Function.update s0 BB.v 2,
    Or.inl ⟨s0, ⟨rfl, htest⟩, by rw [heval]⟩, hpost⟩

/-- **Box failure.** From `s0`, `ctrl` need not stay at `v = -2`. -/
theorem box_failure (ev : Evolution BB) :
    ¬ Sat ev (.box ctrl (.eq (.var BB.v) (.const (-2)))) s0 := by
  have htest : Sat ev (.eq (.var BB.x) (.const 0)) s0 := by
    simp only [Sat, Term.eval, s0]
    norm_num
  have heval : Term.eval s0
      (.mul (.mul (.const (-1)) (.var BB.c)) (.var BB.v)) = 2 := by
    simp only [Term.eval, s0]
    norm_num
  have hrel : ProgRel ev ctrl s0 (Function.update s0 BB.v 2) := by
    simp only [ProgRel, ctrl]
    exact Or.inl ⟨s0, ⟨rfl, htest⟩, by rw [heval]⟩
  intro hbox
  simp only [Sat] at hbox
  have hcon := hbox _ hrel
  simp only [Term.eval] at hcon
  rw [Function.update_self] at hcon
  simp at hcon
  have hne : (2 : ℝ) ≠ -2 :=
    ne_of_gt (lt_trans (neg_lt_zero.mpr zero_lt_two) zero_lt_two)
  exact hne hcon

/-- **Blocked test.** From `x = 0`, the `?¬(x = 0)` branch has no step. -/
theorem blocked_test (ev : Evolution BB) (s : State BB)
    (hx : s BB.x = 0) :
    ¬ ProgRel ev (.test (.not (.eq (.var BB.x) (.const 0)))) s s := by
  simp only [ProgRel, Sat]
  rintro ⟨_, hsat⟩
  simp only [Term.eval] at hsat
  norm_num at hsat
  exact hsat hx

/-- **Nondeterministic assignment reaches any prescribed value.** -/
theorem assignAny_reaches (ev : Evolution BB) (s : State BB) (y : BB)
    (r : ℝ) : ∃ t, ProgRel ev (.assignAny y) s t ∧ t y = r := by
  exact ⟨Function.update s y r, ⟨r, rfl⟩, Function.update_self y r s⟩

/-- **Loop zero steps.** Every state reaches itself by zero iterations. -/
theorem loop_refl (ev : Evolution BB) (a : Program BB) (s : State BB) :
    ProgRel ev (.loop a) s s := by
  simp only [ProgRel]
  exact Relation.ReflTransGen.refl

/-- **Loop two steps.** Two `ctrl` steps compose inside `loop ctrl`. -/
theorem loop_two (ev : Evolution BB) (s u t : State BB)
    (h1 : ProgRel ev ctrl s u) (h2 : ProgRel ev ctrl u t) :
    ProgRel ev (.loop ctrl) s t := by
  simp only [ProgRel]
  exact Relation.ReflTransGen.trans (.single h1) (.single h2)

/-- **ODE box is vacuous under the empty evolution.** -/
theorem ode_box_vacuous (s : State BB) :
    Sat ev0 (.box (.ode [(BB.x, .var BB.v)]
      (.ge (.var BB.x) (.const 0))) (.eq (.var BB.x) (.const 0))) s := by
  simp only [Sat, ProgRel, ev0]
  intro t h
  exact False.elim h

/-- **ODE diamond is empty under the empty evolution.** -/
theorem ode_dia_empty (s : State BB) :
    ¬ Sat ev0 (.dia (.ode [(BB.x, .var BB.v)]
      (.ge (.var BB.x) (.const 0))) (.eq (.var BB.x) (.const 0))) s := by
  simp only [Sat, ProgRel, ev0]
  rintro ⟨t, ht, _⟩
  exact ht

/-- **Bouncing-ball loop under the empty evolution.** Under `ev0`, the body has
no transition. The loop reaches only the starting state by zero iterations, so
the box is equivalent to the postcondition there. -/
theorem bouncingBall_box_ev0 (P : Formula BB) (s : State BB) :
    Sat ev0 (.box bouncingBall P) s ↔ Sat ev0 P s := by
  constructor
  · intro h
    simp only [Sat, ProgRel, bouncingBall] at h
    exact h s Relation.ReflTransGen.refl
  · intro h t ht
    simp only [ProgRel, bouncingBall, ev0] at ht
    induction ht with
    | refl => exact h
    | tail _ hstep _ =>
      obtain ⟨z, hz, _⟩ := hstep
      exact False.elim hz

/-- **Sequence order, positive.** `(x := 1; ?(x = 1))` has a successor from `s0`. -/
theorem seq_assign_then_test (ev : Evolution BB) :
    ∃ t, ProgRel ev (.seq (.assign BB.x (.const 1))
      (.test (.eq (.var BB.x) (.const 1)))) s0 t := by
  simp only [ProgRel, Sat, Term.eval]
  refine ⟨_, _, rfl, rfl, ?_⟩
  rw [Function.update_self]

/-- **Sequence order, negative.** `(?(x = 1); x := 1)` has no successor from `s0`. -/
theorem seq_test_then_assign_none (ev : Evolution BB) :
    ¬ ∃ t, ProgRel ev (.seq (.test (.eq (.var BB.x) (.const 1)))
      (.assign BB.x (.const 1))) s0 t := by
  simp only [ProgRel, Sat, Term.eval, s0]
  rintro ⟨t, u, ⟨rfl, hsat⟩, _⟩
  norm_num at hsat

/-- **Controller skip branch.** At `x = 1`, `ctrl` can stay put. -/
theorem ctrl_skip (ev : Evolution BB) (s : State BB) (hx : s BB.x = 1) :
    ProgRel ev ctrl s s := by
  simp only [ProgRel, ctrl, Sat, Term.eval]
  right
  refine ⟨trivial, ?_⟩
  intro h
  rw [hx] at h
  norm_num at h

/-- **Reflexive comparison.** `v ≥ v` holds at every state. -/
theorem ge_refl (ev : Evolution BB) (s : State BB) :
    Sat ev (.ge (.var BB.v) (.var BB.v)) s := by
  simp only [Sat, Term.eval]
  exact le_rfl

/-- **Existential witness.** `∃ x, x = 5` holds at `s0` (which has `x = 0`). -/
theorem ex_x_eq_five (ev : Evolution BB) :
    Sat ev (.ex BB.x (.eq (.var BB.x) (.const 5))) s0 := by
  simp only [Sat, Term.eval]
  refine ⟨5, ?_⟩
  rw [Function.update_self]
  norm_num

/-- **Universal failure.** `∀ x, x ≥ 0` fails at `s0` (which has `x = 0`). -/
theorem all_x_nonneg_fails (ev : Evolution BB) :
    ¬ Sat ev (.all BB.x (.ge (.var BB.x) (.const 0))) s0 := by
  simp only [Sat, Term.eval]
  intro h
  have h1 := h (-1)
  rw [Function.update_self] at h1
  exact absurd h1 (by norm_num)

/-- **Disjunction via the right.** An `or` can hold with its left disjunct false. -/
theorem or_right_only (ev : Evolution BB) :
    Sat ev (.or (.eq (.var BB.x) (.const 1)) (.eq (.var BB.x) (.const 0))) s0
      ∧ ¬ Sat ev (.eq (.var BB.x) (.const 1)) s0 := by
  refine ⟨?_, ?_⟩
  · simp only [Sat, Term.eval, s0]
    right
    norm_num
  · simp only [Sat, Term.eval, s0]
    norm_num

/-- **Nondeterministic-assignment frame.** From `s0`, `x := *` does not reach
the state that updates `v` to `5`: it changes only `x`. -/
theorem assignAny_frame (ev : Evolution BB) :
    ¬ ProgRel ev (.assignAny BB.x) s0 (Function.update s0 BB.v 5) := by
  simp only [ProgRel]
  rintro ⟨r, hr⟩
  have hne : BB.v ≠ BB.x := by decide
  have h := congrFun hr BB.v
  rw [Function.update_self, Function.update_of_ne hne] at h
  simp only [s0] at h
  have hq : (0:ℚ) < 5 := by decide
  have h5 : (0:ℝ) < 5 := by exact_mod_cast hq
  have hneg : (-2:ℝ) < 0 := neg_lt_zero.mpr zero_lt_two
  have hne5 : (5:ℝ) ≠ -2 := ne_of_gt (lt_trans hneg h5)
  exact hne5 h

/-- **Domain-reading evolution.** An ODE step stays put within the domain. -/
def evD : Evolution BB := fun _ D s t => t = s ∧ s ∈ D

/-- **Domain-reading diamond.** The ODE diamond holds iff the domain and
the postcondition hold at the start state. -/
theorem evD_dia_iff (s : State BB) (sys : List (BB × Term BB))
    (Q P : Formula BB) :
    Sat evD (.dia (.ode sys Q) P) s ↔ Sat evD Q s ∧ Sat evD P s := by
  simp only [Sat, ProgRel, evD, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, ⟨rfl, hQ⟩, hP⟩
    exact ⟨hQ, hP⟩
  · rintro ⟨hQ, hP⟩
    exact ⟨s, ⟨rfl, hQ⟩, hP⟩

/-- **Sums.** `v + c = -1` at `s0` (`v = -2`, `c = 1`). -/
theorem add_eval (ev : Evolution BB) :
    Sat ev (.eq (.add (.var BB.v) (.var BB.c)) (.const (-1))) s0 := by
  simp only [Sat, Term.eval, s0]
  norm_num

/-- **System-reading evolution.** From the start state, moves `x` to the
number of equations in the system and requires the end state in the domain. -/
def evJ : Evolution BB := fun sys D s t =>
  t = Function.update s BB.x (sys.length : ℝ) ∧ t ∈ D

/-- **System-reading diamond.** From `s0`, the `evJ` diamond reaches `x = 1`. -/
theorem evJ_dia :
    Sat evJ (.dia (.ode [(BB.x, .var BB.v)] (.eq (.var BB.x) (.const 1)))
      (.eq (.var BB.x) (.const 1))) s0 := by
  simp only [Sat, ProgRel, evJ, Term.eval]
  exact ⟨Function.update s0 BB.x 1, ⟨by simp, by simp⟩, by simp⟩

/-- **Disjunction via the left.** An `or` can hold with its right disjunct false. -/
theorem or_left_only (ev : Evolution BB) :
    Sat ev (.or (.eq (.var BB.x) (.const 0)) (.eq (.var BB.x) (.const 1))) s0
      ∧ ¬ Sat ev (.eq (.var BB.x) (.const 1)) s0 := by
  refine ⟨?_, ?_⟩
  · simp only [Sat, Term.eval, s0]
    left
    norm_num
  · simp only [Sat, Term.eval, s0]
    norm_num

/-- **Non-valid equation.** `x = 0` is not valid (it fails at `x = 1`). -/
theorem not_valid_x_eq_zero (ev : Evolution BB) :
    ¬ Valid ev (.eq (.var BB.x) (.const 0)) := by
  intro h
  have h1 := h (Function.update s0 BB.x 1)
  simp [Sat, Term.eval] at h1

/-- **Biconditional satisfaction.** `Sat` of `.iff P Q` is `(Sat P ↔ Sat Q)`. -/
theorem sat_iff (ev : Evolution BB) (P Q : Formula BB) (s : State BB) :
    Sat ev (.iff P Q) s ↔ (Sat ev P s ↔ Sat ev Q s) := by
  simp only [Formula.iff, Sat]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

/-- **Comparison with a gap.** `c ≥ 0` holds at `s0`, where `c = 1 > 0`. -/
theorem ge_strict (ev : Evolution BB) :
    Sat ev (.ge (.var BB.c) (.const 0)) s0 := by
  simp only [Sat, Term.eval, s0]
  norm_num

/-- **Assignment frame.** After `x := 1` from `s0`, `v = -2` still holds. -/
theorem assign_frame (ev : Evolution BB) :
    Sat ev (.box (.assign BB.x (.const 1)) (.eq (.var BB.v) (.const (-2)))) s0 := by
  simp only [Sat, ProgRel, Term.eval]
  rintro t rfl
  simp [s0]

/-- **Disjunction with both disjuncts true.** `x = 0 ∨ c = 1` at `s0`. -/
theorem or_both (ev : Evolution BB) :
    Sat ev (.or (.eq (.var BB.x) (.const 0)) (.eq (.var BB.c) (.const 1))) s0 := by
  simp only [Sat, Term.eval, s0]
  norm_num

/-- **Off-endpoint domain reader.** An ODE step stays put when the state with
`x` reset to `1` lies in the domain. -/
def evK : Evolution BB := fun _ D s t => t = s ∧ Function.update s BB.x 1 ∈ D

/-- **Domain read away from the endpoints.** From `s0` (`x = 0`), the `evK`
diamond with domain `x = 1` reaches `x = 0`. -/
theorem evK_dia :
    Sat evK (.dia (.ode [] (.eq (.var BB.x) (.const 1)))
      (.eq (.var BB.x) (.const 0))) s0 := by
  simp only [Sat, ProgRel, evK, Term.eval]
  exact ⟨s0, ⟨rfl, by simp⟩, by simp [s0]⟩

/-- **Universal frame.** `∀ x, v = -2` holds at `s0`. -/
theorem all_frame (ev : Evolution BB) :
    Sat ev (.all BB.x (.eq (.var BB.v) (.const (-2)))) s0 := by
  simp only [Sat, Term.eval]
  intro r
  simp [s0]

/-- **Existential frame.** `∃ x, x = 1 ∧ v = -2` holds at `s0`. -/
theorem ex_frame (ev : Evolution BB) :
    Sat ev (.ex BB.x (.and (.eq (.var BB.x) (.const 1))
      (.eq (.var BB.v) (.const (-2))))) s0 := by
  simp only [Sat, Term.eval]
  refine ⟨1, ?_, ?_⟩ <;> simp [s0]

/-- **Products.** `v * 3 = -6` at `s0` (`v = -2`). -/
theorem mul_eval (ev : Evolution BB) :
    Sat ev (.eq (.mul (.var BB.v) (.const 3)) (.const (-6))) s0 := by
  simp only [Sat, Term.eval, s0]
  norm_num

/-- **Rational constants.** `1/2 = 1` fails at `s0`: constants are not rounded
up (`const_half_sum` rules out rounding down). -/
theorem const_half (ev : Evolution BB) :
    ¬ Sat ev (.eq (.const (1/2)) (.const 1)) s0 := by
  simp only [Sat, Term.eval]
  intro h
  exact absurd (Real.ratCast_lt.mpr (half_lt_self (one_pos (α := ℚ))))
    (by rw [h]; exact lt_irrefl _)

/-- **Rational halves.** `1/2 + 1/2 = 1` at `s0`: constants keep their
fractional part. -/
theorem const_half_sum (ev : Evolution BB) :
    Sat ev (.eq (.add (.const (1/2)) (.const (1/2))) (.const 1)) s0 := by
  simp only [Sat, Term.eval, ← Real.mk_const, ← Real.mk_add, ← CauSeq.const_add,
    add_halves]

/-- **Disjunction with both disjuncts false.** `x = 1 ∨ c = 0` fails at `s0`. -/
theorem or_neither (ev : Evolution BB) :
    ¬ Sat ev (.or (.eq (.var BB.x) (.const 1)) (.eq (.var BB.c) (.const 0))) s0 := by
  simp only [Sat, Term.eval, s0]
  norm_num

/-- **Existential failure.** `∃ x, v = 0` fails at `s0`: choosing `x` leaves
`v = -2`. -/
theorem ex_v_eq_zero_fails (ev : Evolution BB) :
    ¬ Sat ev (.ex BB.x (.eq (.var BB.v) (.const 0))) s0 := by
  simp only [Sat, Term.eval]
  rintro ⟨r, hr⟩
  simp [s0] at hr

#print axioms Cslib.DL.sat_dia_iff_not_box_not
#print axioms Cslib.DL.valid_dual
#print axioms CSLibExtTest.Logics.DL.Basic.ctrl_safe
#print axioms CSLibExtTest.Logics.DL.Basic.dia_witness
#print axioms CSLibExtTest.Logics.DL.Basic.box_failure
#print axioms CSLibExtTest.Logics.DL.Basic.blocked_test
#print axioms CSLibExtTest.Logics.DL.Basic.assignAny_reaches
#print axioms CSLibExtTest.Logics.DL.Basic.loop_refl
#print axioms CSLibExtTest.Logics.DL.Basic.loop_two
#print axioms CSLibExtTest.Logics.DL.Basic.ode_box_vacuous
#print axioms CSLibExtTest.Logics.DL.Basic.ode_dia_empty
#print axioms CSLibExtTest.Logics.DL.Basic.bouncingBall_box_ev0
#print axioms CSLibExtTest.Logics.DL.Basic.seq_assign_then_test
#print axioms CSLibExtTest.Logics.DL.Basic.seq_test_then_assign_none
#print axioms CSLibExtTest.Logics.DL.Basic.ctrl_skip
#print axioms CSLibExtTest.Logics.DL.Basic.ge_refl
#print axioms CSLibExtTest.Logics.DL.Basic.ex_x_eq_five
#print axioms CSLibExtTest.Logics.DL.Basic.all_x_nonneg_fails
#print axioms CSLibExtTest.Logics.DL.Basic.or_right_only
#print axioms CSLibExtTest.Logics.DL.Basic.assignAny_frame
#print axioms CSLibExtTest.Logics.DL.Basic.evD_dia_iff
#print axioms CSLibExtTest.Logics.DL.Basic.add_eval
#print axioms CSLibExtTest.Logics.DL.Basic.evJ_dia
#print axioms CSLibExtTest.Logics.DL.Basic.or_left_only
#print axioms CSLibExtTest.Logics.DL.Basic.not_valid_x_eq_zero
#print axioms CSLibExtTest.Logics.DL.Basic.sat_iff
#print axioms CSLibExtTest.Logics.DL.Basic.ge_strict
#print axioms CSLibExtTest.Logics.DL.Basic.assign_frame
#print axioms CSLibExtTest.Logics.DL.Basic.or_both
#print axioms CSLibExtTest.Logics.DL.Basic.evK_dia
#print axioms CSLibExtTest.Logics.DL.Basic.all_frame
#print axioms CSLibExtTest.Logics.DL.Basic.ex_frame
#print axioms CSLibExtTest.Logics.DL.Basic.mul_eval
#print axioms CSLibExtTest.Logics.DL.Basic.const_half
#print axioms CSLibExtTest.Logics.DL.Basic.const_half_sum
#print axioms CSLibExtTest.Logics.DL.Basic.or_neither
#print axioms CSLibExtTest.Logics.DL.Basic.ex_v_eq_zero_fails

end CSLibExtTest.Logics.DL.Basic
