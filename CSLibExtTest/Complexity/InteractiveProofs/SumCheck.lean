/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.InteractiveProofs.SumCheck
public import Mathlib.Algebra.Field.ZMod

/-!
# Tests for operator-by-operator protocols

* The root bound for `X ^ 2` and `X` over `ZMod 5`.
* A one-round sum-check over `ZMod 5` for `f = X ^ 2`, whose sum over `{0, 1}` is `1`: the honest
  prover is accepted on every challenge, and from the false claim `0` every prover is accepted on
  at most `2` of the `5` challenges.
* A `k`-round sum-check over any finite field for the constant function `1` on `{0, 1} ^ k`, with
  constant honest polynomials (degree bound `0`): from any claim other than `2 ^ k` every prover
  is rejected on every challenge vector.
* Shamir's `∀`, `∃` and linearization operators have the operator type the protocol expects.
-/

@[expose] public section

namespace Cslib.Complexity.SumCheckTests

open Polynomial Cslib.Complexity.SumCheck

instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- `X ^ 2` and `X` agree on at most two points of `ZMod 5`. -/
example :
    (Finset.univ.filter fun r : ZMod 5 => (X ^ 2 : (ZMod 5)[X]).eval r = (X : (ZMod 5)[X]).eval r
      ).card ≤ 2 := by
  refine card_filter_eval_eq_le (fun h => ?_) (by simp) (by simp)
  have := congrArg natDegree h
  simp at this

/-- The sum-check operator: `Op g = g(0) + g(1)`. -/
noncomputable def sumOp {F : Type*} [Semiring F] : ℕ → List F → F[X] → F :=
  fun _ _ g => g.eval 0 + g.eval 1

/-- Truth function of the one-round sum-check of `X ^ 2`: `T 0 rs = 1` and
`T i rs = (rs.headD 0) ^ 2` for `i ≠ 0`. -/
def squareT : ℕ → List (ZMod 5) → ZMod 5 :=
  fun i rs => if i = 0 then 1 else rs.headD 0 ^ 2

/-- Honest polynomials of the one-round sum-check of `X ^ 2`: `H i rs = X ^ 2`. -/
noncomputable def squareH : ℕ → List (ZMod 5) → (ZMod 5)[X] :=
  fun _ _ => X ^ 2

theorem squareH_isHonest : IsHonest 1 2 sumOp squareT squareH where
  natDegree_le _ _ _ _ := by simp [squareH]
  op_eq i hi rs _ := by
    obtain rfl : i = 0 := by omega
    simp [squareT, sumOp, squareH]
  eval_eq i hi rs r hrs := by
    obtain rfl : i = 0 := by omega
    cases rs with
    | nil => simp [squareT, squareH]
    | cons a l => simp at hrs

/-- Completeness: the honest prover is accepted on every challenge. -/
example (r : Fin 1 → ZMod 5) : accepts 2 sumOp squareT 1 (honestProver squareH) r = true :=
  accepts_honest squareH_isHonest r

/-- Soundness: from the false claim `0` every prover is accepted on at most two challenges. -/
example (P : List (ZMod 5) → (ZMod 5)[X]) :
    (Finset.univ.filter fun r : Fin 1 → ZMod 5 => accepts 2 sumOp squareT 0 P r = true).card
      ≤ 2 := by
  simpa using card_accepts_le squareH_isHonest P (c₀ := 0) (by simp [squareT])

section Constant

variable {F : Type*} [Field F]

/-- Truth function of the sum-check of the constant `1` on `{0, 1} ^ k`:
`T i rs = 2 ^ (k - i)`. -/
def constT (k : ℕ) : ℕ → List F → F :=
  fun i _ => 2 ^ (k - i)

/-- Honest polynomials of the sum-check of the constant `1` on `{0, 1} ^ k`:
`H i rs = C (2 ^ (k - i - 1))`. -/
noncomputable def constH (k : ℕ) : ℕ → List F → F[X] :=
  fun i _ => C (2 ^ (k - i - 1))

theorem constH_isHonest (k : ℕ) : IsHonest k 0 sumOp (constT (F := F) k) (constH k) where
  natDegree_le _ _ _ _ := by simp [constH]
  op_eq i hi _ _ := by
    obtain ⟨j, hj⟩ : ∃ j, k - i = j + 1 := ⟨k - i - 1, by omega⟩
    simp only [constT, constH, sumOp, eval_C]
    rw [hj, Nat.add_sub_cancel, pow_succ]
    ring
  eval_eq _ _ _ _ _ := by simp [constT, constH, Nat.sub_sub]

/-- With degree bound `0`, a false initial claim is rejected on every challenge vector. -/
example [Fintype F] [DecidableEq F] (k : ℕ) (P : List F → F[X]) (c₀ : F) (h : c₀ ≠ 2 ^ k) :
    (Finset.univ.filter fun r : Fin k → F => accepts 0 sumOp (constT k) c₀ P r = true).card
      = 0 := by
  have := card_accepts_le (constH_isHonest k) P (c₀ := c₀) (by simpa [constT] using h)
  simpa using this

end Constant

/-- Shamir's operators. `∀`: `Op g = g(1) g(0)`. -/
noncomputable def forallOp {F : Type*} [CommRing F] : ℕ → List F → F[X] → F :=
  fun _ _ g => g.eval 1 * g.eval 0

/-- `∃`: `Op g = 1 - (1 - g(1)) (1 - g(0))`. -/
noncomputable def existsOp {F : Type*} [CommRing F] : ℕ → List F → F[X] → F :=
  fun _ _ g => 1 - (1 - g.eval 1) * (1 - g.eval 0)

/-- Linearization in a variable whose current value is the challenge drawn in round `j`:
`Op g = x g(1) + (1 - x) g(0)` with `x = rs[j]` (or `0` before round `j`). -/
noncomputable def linOp {F : Type*} [CommRing F] (j : ℕ) : ℕ → List F → F[X] → F :=
  fun _ rs g => rs.getD j 0 * g.eval 1 + (1 - rs.getD j 0) * g.eval 0

/-- A schedule mixing the three operators is an operator map accepted by `accepts`. -/
noncomputable example (P : List (ZMod 5) → (ZMod 5)[X]) (r : Fin 3 → ZMod 5) : Bool :=
  accepts 2 (fun i => if i = 0 then forallOp i else if i = 1 then existsOp i else linOp 0 i)
    (fun _ _ => 0) 0 P r

end Cslib.Complexity.SumCheckTests
