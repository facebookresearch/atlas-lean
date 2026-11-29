/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Logic.Function.Iterate
public import MathlibExt.NumberTheory.Collatz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Collatz functions

A finite table of rational affine rules specifies a natural-valued function exactly when
both the initial value and the increment on every residue class are natural numbers.
`GeneralizedCollatz.problem` constructs the evaluator and the set of inputs for which every
positive starting value reaches one. The map itself is defined at zero as well.

This follows Endrullis, Grabmayer and Hendriks, *Complexity of Fractran and Productivity*,
[arXiv:0903.4366v3](https://arxiv.org/abs/0903.4366v3), p. 6, after Theorem 2.2.
Poonen, *Undecidable Problems: A Sampler*, [arXiv:1204.0299v2](https://arxiv.org/abs/1204.0299v2),
§10.2, gives the positive-to-positive convention and the classical odd and even rules.
-/

@[expose] public section

namespace GeneralizedCollatz

/-- Rational affine rules, indexed by the residues modulo a positive period. -/
structure Table where
  period : ℕ
  period_pos : 0 < period
  slope : Fin period → ℚ
  intercept : Fin period → ℚ

namespace Table

/-- The row selected by the actual remainder of the input. -/
def residue (T : Table) (n : ℕ) : Fin T.period :=
  ⟨n % T.period, Nat.mod_lt _ T.period_pos⟩

/-- Apply the selected rule in the rationals, without any rounding. -/
def value (T : Table) (n : ℕ) : ℚ := T.slope (T.residue n) * n + T.intercept (T.residue n)

/-- The output at the least nonnegative representative of the row. -/
def initial (T : Table) (i : Fin T.period) : ℚ := T.slope i * i.val + T.intercept i

/-- The change in output on advancing one period in the row. -/
def increment (T : Table) (i : Fin T.period) : ℚ := T.slope i * T.period

/-- In each row, both the initial value and the increment must equal natural casts.
For a natural cast its reduced numerator recovers the unique possible witness. -/
def Admissible (T : Table) : Prop :=
  ∀ i, ((T.initial i).num.toNat : ℚ) = T.initial i ∧
    ((T.increment i).num.toNat : ℚ) = T.increment i

instance (T : Table) : Decidable T.Admissible := by
  unfold Admissible
  infer_instance

private theorem natural_increment {r d : ℚ}
    (h : ∀ t : ℕ, ∃ y : ℕ, (y : ℚ) = r + d * t) : ∃ k : ℕ, (k : ℚ) = d := by
  obtain ⟨u, hu⟩ := h 0
  obtain ⟨v, hv⟩ := h 1
  simp only [Nat.cast_zero, mul_zero, add_zero] at hu
  simp only [Nat.cast_one, mul_one] at hv
  have huv : u ≤ v := by
    by_contra! hlt
    have hgap : (v : ℚ) + 1 ≤ u := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hd : d ≤ -1 := by linarith
    obtain ⟨w, hw⟩ := h (u + 1)
    push_cast at hw
    have hneg := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (u : ℚ) + 1)
    linarith [Nat.cast_nonneg (α := ℚ) w]
  exact ⟨v - u, by rw [Nat.cast_sub huv]; linarith⟩

/-- Along a single residue class the rational outputs form an arithmetic progression. -/
theorem value_progression (T : Table) (i : Fin T.period) (t : ℕ) :
    T.value (i.val + T.period * t) = T.initial i + T.increment i * t := by
  have hrow : T.residue (i.val + T.period * t) = i := by
    apply Fin.ext
    exact (Nat.add_mul_mod_self_left ..).trans (Nat.mod_eq_of_lt i.isLt)
  simp only [value, hrow, initial, increment, Nat.cast_add, Nat.cast_mul]
  ring

end Table

/-- Inputs to the orbit problem are precisely the tables passing the finite test. -/
abbrev Input := {T : Table // T.Admissible}

/-- Compute in naturals using the initial value and the increment of the input's row. -/
def eval (C : Input) (n : ℕ) : ℕ :=
  let T := C.val
  let i := T.residue n
  (T.initial i).num.toNat + (T.increment i).num.toNat * (n / T.period)

/-- Casting the computed output back to the rationals recovers the selected affine rule. -/
theorem cast_eval (C : Input) (n : ℕ) : (eval C n : ℚ) = C.val.value n := by
  let T := C.val
  let i := T.residue n
  have h := T.value_progression i (n / T.period)
  rw [show i.val + T.period * (n / T.period) = n from Nat.mod_add_div ..] at h
  change (((T.initial i).num.toNat + (T.increment i).num.toNat * (n / T.period) : ℕ) : ℚ) = _
  rw [Nat.cast_add, Nat.cast_mul, (C.property i).1, (C.property i).2]
  exact h.symm

/-- The finite test is equivalent to natural-valuedness at *every* input. -/
theorem Table.admissible_iff (T : Table) :
    T.Admissible ↔ ∀ n, ∃ y : ℕ, (y : ℚ) = T.value n := by
  refine ⟨fun h n ↦ ⟨eval ⟨T, h⟩ n, cast_eval ⟨T, h⟩ n⟩, ?_⟩
  intro h i
  have hrow (t : ℕ) : ∃ y : ℕ, (y : ℚ) = T.initial i + T.increment i * t :=
    (T.value_progression i t) ▸ h (i.val + T.period * t)
  obtain ⟨u, hu⟩ := hrow 0
  simp only [Nat.cast_zero, mul_zero, add_zero] at hu
  obtain ⟨k, hk⟩ := natural_increment hrow
  simp [← hu, ← hk]

/-- The classical table has slope `1/2` on even inputs and rule `3*n + 1` on odd inputs. -/
def classicalInput : Input :=
  ⟨{ period := 2, period_pos := by decide,
     slope := fun i ↦ if i.val = 0 then 1 / 2 else 3,
     intercept := fun i ↦ if i.val = 0 then 0 else 1 }, by decide +kernel⟩

/-- The classical period-two table represents the ordinary (unaccelerated) Collatz step. -/
theorem eval_classical : eval classicalInput = Nat.collatzStep := by
  funext n
  apply Rat.natCast_injective
  rw [cast_eval]
  change (if n % 2 = 0 then 1 / 2 else 3) * (n : ℚ) + (if n % 2 = 0 then 0 else 1) =
    ((if n % 2 = 0 then n / 2 else 3 * n + 1 : ℕ) : ℚ)
  by_cases h : n % 2 = 0
  · simp only [h, ite_true, add_zero]
    rw [Rat.natCast_div _ _ (Nat.dvd_of_mod_eq_zero h)]
    ring
  · simp [h]

/-- The finite input criterion, its natural-valued semantics, the yes-instances of the orbit
problem, and the specialization to the classical Collatz map. -/
structure Problem where
  /-- Evaluate the rational input as a natural-valued map. -/
  step : Input → ℕ → ℕ
  /-- Certified tables for which every positive starting value reaches one. -/
  yes : Set Input
  admissible_iff : ∀ T : Table, T.Admissible ↔ ∀ n, ∃ y : ℕ, (y : ℚ) = T.value n
  step_spec : ∀ (C : Input) (n : ℕ), (step C n : ℚ) = C.val.value n
  represents_iff : ∀ (T : Table) (f : ℕ → ℕ),
    (∀ n, (f n : ℚ) = T.value n) ↔ ∃ h : T.Admissible, step ⟨T, h⟩ = f
  mem_yes : ∀ C, C ∈ yes ↔ ∀ x : ℕ, 0 < x → ∃ k : ℕ, (step C)^[k] x = 1
  classical_step : step classicalInput = Nat.collatzStep
  classical_iterate : ∀ k, (step classicalInput)^[k] = Nat.collatzIterate k

/-- The generalized Collatz problem on natural-valued, residue-wise rational affine maps.
The map is defined on all naturals; only the starting value in the reach-one question must be
positive. The period-two rules give the usual Collatz map and its iterates. -/
def problem : Problem where
  step := eval
  yes := {C | ∀ x : ℕ, 0 < x → ∃ k : ℕ, (eval C)^[k] x = 1}
  admissible_iff := Table.admissible_iff
  step_spec := cast_eval
  represents_iff T f := by
    constructor
    · intro hf
      have h := T.admissible_iff.mpr fun n ↦ ⟨f n, hf n⟩
      exact ⟨h, funext fun n ↦ Rat.natCast_injective ((cast_eval ⟨T, h⟩ n).trans (hf n).symm)⟩
    · rintro ⟨h, rfl⟩
      exact cast_eval ⟨T, h⟩
  mem_yes _ := Iff.rfl
  classical_step := eval_classical
  classical_iterate k := by
    rw [eval_classical]
    induction k with
    | zero => rfl
    | succ k ih =>
      funext n
      rw [Function.iterate_succ_apply', ih]
      rfl

end GeneralizedCollatz
