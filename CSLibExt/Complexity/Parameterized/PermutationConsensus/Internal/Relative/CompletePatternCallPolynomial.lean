/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.CompletePatternCallEnum
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestSizeKRoot
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Uniform clock bound for complete pattern leaves -/

namespace Cslib.Complexity.CompletePatternCall

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.BinaryNatEncoding
open Cslib.Complexity.PermutationConsensus.ClosestSearch (moveCount)
open Cslib.Complexity.PolynomialEncoding
open CompletePatternCallContext (context fields)
open PermutationOrbitMinimum (unary)

private theorem square_dominates (X : ℕ) (h : 1 ≤ X) : X ≤ X ^ 2 := by
  simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left X h

private theorem powers_up {X i j : ℕ} (hX : 1 ≤ X) (h : i ≤ j) : X ^ i ≤ X ^ j :=
  Nat.pow_le_pow_right (by omega) h

private theorem leaf_formula (k L r : ℕ) :
    CompletePatternLeaf.time true k L r =
      26 * k ^ 4 + 66 * k ^ 3 + 123 * k ^ 2 + 104 * k +
        8 * k * L + 5 * k ^ 2 * L + 4 * L + 4 * r + 59 := by
  simp only [CompletePatternLeaf.time, ZeroBasedPermutationCheck.time,
    ZeroBasedPermutationCheck.roundTime, PermutationPatternEligibility.time,
    PermutationSupportList.time, PermutationSupportList.roundTime, PermutationMoveCount.time,
    PermutationMoveCount.roundTime, PermutationOrbitMinimum.time, PermutationOrbitMinimum.roundTime,
    PermutationPatternShape.time, PermutationSuccessorSeed.Rotation.time,
    PermutationIdentityTable.time, PermutationTableCompose.time, PermutationTableCompose.roundTime,
    BoundedBinaryCursor.time, BoundedBinaryCursor.roundTime, ite_true]
  ring

private theorem leaf_bound (b : Bool) (k L r X : ℕ) (hX : 1 ≤ X)
    (hk : k ≤ X) (hL : L ≤ 3 * X ^ 2) (hr : r ≤ X) :
    CompletePatternLeaf.time b k L r ≤ 500 * X ^ 4 := by
  have hMode : CompletePatternLeaf.time b k L r ≤ CompletePatternLeaf.time true k L r := by
    cases b
    · simp only [CompletePatternLeaf.time, PermutationPatternEligibility.time,
        Bool.false_eq_true, ite_false, ite_true, Nat.add_zero]
      omega
    · exact le_rfl
  apply hMode.trans
  rw [leaf_formula]
  calc
    _ ≤ 26 * X ^ 4 + 66 * X ^ 3 + 123 * X ^ 2 + 104 * X +
        8 * X * (3 * X ^ 2) + 5 * X ^ 2 * (3 * X ^ 2) + 4 * (3 * X ^ 2) + 4 * X + 59 := by gcongr
    _ = 41 * X ^ 4 + 90 * X ^ 3 + 135 * X ^ 2 + 108 * X + 59 := by ring
    _ ≤ 500 * X ^ 4 := by
      have h₁ : X ≤ X ^ 4 := by simpa only [pow_one] using powers_up hX (show 1 ≤ 4 by decide)
      have h₂ := powers_up hX (show 2 ≤ 4 by decide)
      have h₃ := powers_up hX (show 3 ≤ 4 by decide)
      have h₀ := Nat.one_le_pow 4 X (by omega)
      omega

private theorem repeat_length (w : List Bool) (k : ℕ) :
    (RepeatDelimited.bits w k).length = k * (2 * w.length + 1) := by
  induction k with
  | zero => simp [RepeatDelimited.bits]
  | succ k ih =>
    rw [RepeatDelimited.bits_succ, List.length_append, length_delimit, ih]
    ring

private theorem packing_length (F : ClosestPatternContext.Fields) :
    (ClosestPatternContext.bits F).length = 2 * ClosestPatternContext.size F + 7 := by
  simp only [ClosestPatternContext.bits, ClosestPatternContext.size, List.length_append,
    length_delimit]
  omega

private theorem root_formula (F : ClosestPatternContext.Fields) (k : ℕ) :
    ClosestFixedPatternRoot.time F k =
      55 * k * F.marker.length + 45 * k + 13 * ClosestPatternContext.size F + 82 := by
  simp only [ClosestFixedPatternRoot.time, ClosestFixedPatternRoot.body, RepeatDelimited.time,
    ClosestPatternContext.time, packing_length, List.length_append, length_delimit,
    repeat_length, List.length_replicate]
  ring

private theorem root_bound (F : ClosestPatternContext.Fields) (k X : ℕ) (hX : 1 ≤ X)
    (hk : k ≤ X) (hm : F.marker.length ≤ X) (hF : ClosestPatternContext.size F ≤ 7 * X ^ 2) :
    ClosestFixedPatternRoot.time F k ≤ 273 * X ^ 2 := by
  rw [root_formula]
  calc
    _ ≤ 55 * X * X + 45 * X + 13 * (7 * X ^ 2) + 82 := by gcongr
    _ ≤ 273 * X ^ 2 := by
      have h₁ := square_dominates X hX
      have h₂ := Nat.one_le_pow 2 X (by omega)
      have hEq : 55 * X * X = 55 * X ^ 2 := by ring
      omega

/- Physical size measure shared by all complete pattern leaves at degree `k`. -/
def majorantSize (targetBits : List Bool) (n k rad : ℕ) : ℕ :=
  (ClosestSizeKRoot.sharedContext targetBits n rad).length + rad + k + 1

/- Constant independent of the mode, degree, context, and candidate row. -/
noncomputable def majorantCoefficient : ℕ :=
  900 + 273 * MetaMathlibExt.TM2Composition.pushBound rootMachine +
    ClosestPartialLabels.hostCoefficient * 6 ^ 10

/- The leaf context produced by the size driver is the exact context parsed by the call. -/
theorem context_eq_sizeRoot {n : ℕ} (k rad : ℕ) (qs : List (Equiv.Perm (Fin n))) :
    context n k rad qs = ClosestSizeKRoot.leafContext
      (bitEncode (qs.map PermutationPaddedDistance.values)) n k rad := rfl

private theorem move_constant (s h : ℕ) : s + (h + 2) = (s + 2) + h := by omega

private theorem add_coefficients (a b x v : ℕ) :
    a * x * v + b * x * v = (a + b) * x * v := by ring

/- The actual complete-leaf clock is bounded uniformly, including on invalid rows.
The only non-polynomial factor is the already verified fixed-pattern traversal multiplier. -/
theorem time_le_majorant {n k : ℕ} (b : Bool) (rad : ℕ) (qs : List (Equiv.Perm (Fin n)))
    (xs : List (Fin k)) (hlen : xs.length = k) :
    let X := majorantSize (bitEncode (qs.map PermutationPaddedDistance.values)) n k rad
    time b k rad qs (bitEncode (xs.map Fin.val)) ≤
      majorantCoefficient * X ^ 20 * (8 * rad ^ 2 + 1) ^ k := by
  let target := bitEncode (qs.map PermutationPaddedDistance.values)
  let row := bitEncode (xs.map Fin.val)
  let X := majorantSize target n k rad
  let D := fields n k rad qs
  let F : ClosestPatternContext.Fields :=
    ⟨row, D .targets, D .marker, D .real, unary k, D .ambient, D .radius⟩
  let push := MetaMathlibExt.TM2Composition.pushBound rootMachine
  let H := ClosestPartialLabels.hostCoefficient
  let V := (8 * rad ^ 2 + 1) ^ k
  have hXeq : X = 2 * (target.length + n.size + n + rad) + 4 + rad + k + 1 := by
    simp only [X, majorantSize, ClosestSizeKRoot.sharedContext, List.length_append,
      length_delimit, length_encodeNat, List.length_replicate]
    omega
  have hX : 1 ≤ X := by omega
  have hk : k ≤ X := by omega
  have hn : n ≤ X := by omega
  have hns : n.size ≤ X := by omega
  have hr : rad ≤ X := by omega
  have hShared : target.length + n.size + n + rad ≤ X := by omega
  have hsq := square_dominates X hX
  have hsqpos := Nat.one_le_pow 2 X (by omega)
  have hRow0 : row.length ≤ k * (2 * k + 1) := by
    have h := PermutationTableCompose.encodeRow_length_le xs
    rwa [hlen] at h
  have hRow : row.length ≤ 3 * X ^ 2 := by
    calc
      _ ≤ k * (2 * k + 1) := hRow0
      _ ≤ X * (2 * X + 1) := by gcongr
      _ = 2 * X ^ 2 + X := by ring
      _ ≤ 3 * X ^ 2 := by omega
  have hFsize : ClosestPatternContext.size F = row.length +
      (target.length + n.size + n + rad) + n + 2 * k := by
    simp only [F, D, fields, ClosestPatternContext.size, List.length_replicate,
      bitEncode_nat, length_encodeNat]
    unfold target
    omega
  have hFb : ClosestPatternContext.size F ≤ 7 * X ^ 2 := by omega
  have hMrk : F.marker.length ≤ X := by
    change (bitEncode n).length ≤ X
    rw [bitEncode_nat, length_encodeNat]
    exact hns
  have hCtx : (context n k rad qs).length ≤ 6 * X := by
    rw [context_eq_sizeRoot]
    change (ClosestSizeKRoot.leafContext target n k rad).length ≤ _
    simp only [ClosestSizeKRoot.leafContext, List.length_append, length_delimit,
      length_encodeNat, List.length_replicate]
    omega
  have hRoot := root_bound F k X hX hk hMrk hFb
  have hCheck := leaf_bound b k row.length rad X hX hk hRow hr
  have hP2 := powers_up hX (show 2 ≤ 20 by decide)
  have hP4 := powers_up hX (show 4 ≤ 20 by decide)
  have hOne := Nat.one_le_pow 20 X (by omega)
  have hV : 1 ≤ V := Nat.one_le_pow _ _ (by omega)
  let W := row.length + target.length + n.size + n + k + rad + 1
  have hW : W + 1 ≤ 6 * X ^ 2 := by dsimp only [W]; omega
  have hHost : H * (W + 1) ^ 10 * V ≤ (H * 6 ^ 10) * X ^ 20 * V := by
    calc
      _ ≤ H * (6 * X ^ 2) ^ 10 * V := by gcongr
      _ = _ := by rw [Nat.mul_pow, ← pow_mul]; ring
  have hPush := Nat.mul_le_mul_left push hRoot
  have hPush' : push * ClosestFixedPatternRoot.time F k ≤ (273 * push) * X ^ 2 := by
    calc
      _ ≤ push * (273 * X ^ 2) := hPush
      _ = _ := by ring
  let setup := 3 * (context n k rad qs).length + 7 +
    (1 + CompletePatternLeaf.time b k row.length rad) + (2 * row.length + 2) + (2 * k + 2) +
    ClosestFixedPatternRoot.time F k +
    (ClosestPatternContext.size F + push * ClosestFixedPatternRoot.time F k + 1) + 2
  have hSetup : setup ≤ (900 + 273 * push) * X ^ 20 := by
    dsimp only [setup]
    have hc := Nat.mul_le_mul_left (273 * push) hP2
    have he : (900 + 273 * push) * X ^ 20 = 900 * X ^ 20 + (273 * push) * X ^ 20 := by ring
    rw [he]
    omega
  have hSetup' : setup ≤ (900 + 273 * push) * X ^ 20 * V := by
    calc
      _ ≤ (900 + 273 * push) * X ^ 20 := hSetup
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  change 3 * (context n k rad qs).length + 7 + (1 + CompletePatternLeaf.time b k row.length rad) +
    (2 * row.length + 2) + (2 * k + 2) + ClosestFixedPatternRoot.time F k +
    (ClosestPatternContext.size F + push * ClosestFixedPatternRoot.time F k + 1) +
    (H * (W + 1) ^ 10 * V + 2) ≤ (900 + 273 * push + H * 6 ^ 10) * X ^ 20 * V
  calc
    _ = setup + H * (W + 1) ^ 10 * V := move_constant _ _
    _ ≤ (900 + 273 * push) * X ^ 20 * V + (H * 6 ^ 10) * X ^ 20 * V := Nat.add_le_add hSetup' hHost
    _ = _ := add_coefficients _ _ _ _

/- The same bound for the exact `ClosestLazyEnum.CompleteLeaf.cost` used by `static_run`. -/
theorem component_cost_le_majorant {n k : ℕ} (b : Bool) (rad : ℕ)
    (qs : List (Equiv.Perm (Fin n))) (hqs : ∀ q ∈ qs, moveCount q ≤ 2 * rad)
    (xs : List (Fin k)) (hlen : xs.length = k) :
    let target := bitEncode (qs.map PermutationPaddedDistance.values)
    let X := majorantSize target n k rad
    (component rad qs hqs b).cost k (ClosestSizeKRoot.leafContext target n k rad) (xs.map Fin.val) ≤
      majorantCoefficient * X ^ 20 * (8 * rad ^ 2 + 1) ^ k :=
  time_le_majorant b rad qs xs hlen

end Cslib.Complexity.CompletePatternCall
