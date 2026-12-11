/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationRelativeFamily
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationTwoRadiusFilter
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBudgetClock
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestCountUnaryNat
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestSizeKRoot
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestTypedWorklist

/-! # Closest Relative Prep Bounds -/

@[expose] public section

namespace Cslib.Complexity.ClosestRelativePrepBounds

open Equiv MetaMathlibExt.BitstringEncoding MetaMathlibExt.BinaryNatEncoding
open Cslib.Complexity.PolynomialEncoding

variable {n : ℕ}

/- The radius used for relative permutations in the two modes. -/
def relativeRadius (block : Bool) (d : ℕ) : ℕ := if block then 2*d else d

lemma relativeRadius_le (block : Bool) (d : ℕ) : relativeRadius block d ≤ 2*d := by
  cases block <;> simp [relativeRadius]; omega

/- The anchored degree and target count fit the canonical input bit length (up to one). -/
lemma anchored_input_bounds (p : Perm (Fin n)) (qs : List (Perm (Fin n))) :
    let L := (PermutationRelativeFamily.familyBits (p :: qs)).length
    n+1 ≤ L+1 ∧ qs.length ≤ L := by
  obtain ⟨hn,hN⟩ := PermutationRelativeFamily.input_bounds p qs
  exact ⟨Nat.succ_le_succ hn, Nat.le_of_succ_le hN⟩

/- The result consists of at most one table frame per target. -/
lemma relative_frame_length (block : Bool) (p : Perm (Fin n)) (qs : List (Perm (Fin n))) :
    (PermutationRelativeFamily.resultBits block p qs).length ≤
      qs.length * (2*((n+1)*(2*(n+1)+1))+1) := by
  unfold PermutationRelativeFamily.resultBits
  have h := DepthFirst.Typed.frames_length_le
    (qs.map fun q => PermutationOrbitMinimum.table (PermutationRelativeFamily.relative block p q))
    ((n+1)*(2*(n+1)+1)) (by
      intro w hw
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hw
      exact PermutationSuccessorSeed.table_length_le _)
  simpa only [List.length_map] using h

/- Canonically re-encoding the relative family costs at most a cubic number of bits. -/
lemma result_length_le_cubic (block : Bool) (p : Perm (Fin n)) (qs : List (Perm (Fin n))) :
    let L := (PermutationRelativeFamily.familyBits (p :: qs)).length
    (PermutationRelativeFamily.resultBits block p qs).length ≤ 7*(L+1)^3 := by
  let L := (PermutationRelativeFamily.familyBits (p :: qs)).length
  let V := L+1
  have hV : 1 ≤ V := by dsimp only [V]; omega
  have hV2 : V ≤ V^2 := by
    simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left V hV
  have h01 : 1 ≤ V^2 := hV.trans hV2
  obtain ⟨hm,hN⟩ := anchored_input_bounds p qs
  have hN' : qs.length ≤ V := hN.trans (Nat.le_succ L)
  have hB : (n+1)*(2*(n+1)+1) ≤ V*(2*V+1) := Nat.mul_le_mul hm (by omega)
  have hquad : 2*((n+1)*(2*(n+1)+1))+1 ≤ 7*V^2 := by
    have he : 2*(V*(2*V+1))+1 = 4*V^2+2*V+1 := by ring
    have hh := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hB) 1
    rw [he] at hh
    omega
  calc
    _ ≤ qs.length * (2*((n+1)*(2*(n+1)+1))+1) := relative_frame_length block p qs
    _ ≤ V * (7*V^2) := Nat.mul_le_mul hN' hquad
    _ = 7*V^3 := by ring

/- Shared-context bytes supplied to each size trial, including all four delimiters. -/
lemma shared_context_length_le (block : Bool) (p : Perm (Fin n)) (qs : List (Perm (Fin n))) (d :
  ℕ) :
    let L := (PermutationRelativeFamily.familyBits (p :: qs)).length
    let U := L+d+1
    let r := relativeRadius block d
    (ClosestSizeKRoot.sharedContext (PermutationRelativeFamily.resultBits block p qs) (n+1)
      r).length ≤ 30*U^3 := by
  let L := (PermutationRelativeFamily.familyBits (p :: qs)).length
  let U := L+d+1
  let r := relativeRadius block d
  let B := (PermutationRelativeFamily.resultBits block p qs).length
  have hU : 0 < U := by dsimp only [U]; omega
  have h1 : U ≤ U^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hU (by decide : 1 ≤ 3)
  have h0 : 1 ≤ U^3 := Nat.pow_pos hU
  have hL : L+1 ≤ U := by dsimp only [U]; omega
  have hB : B ≤ 7*U^3 := (result_length_le_cubic block p qs).trans
    (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left hL 3))
  have hm : n+1 ≤ U := (anchored_input_bounds p qs).1.trans hL
  have hs : (n+1).size ≤ U := (BoundedBinaryCursor.size_le_of_le (show n+1 ≤
    n+1 from le_rfl)).trans hm
  have hr : r ≤ 2 * U := by
    refine (relativeRadius_le block d).trans (Nat.mul_le_mul_left 2 ?_)
    dsimp only [U]
    omega
  have he : (ClosestSizeKRoot.sharedContext (PermutationRelativeFamily.resultBits block p qs)
    (n+1) r).length =
      2*B+2*(n+1).size+2*(n+1)+2*r+4 := by
    simp only [ClosestSizeKRoot.sharedContext, List.length_append, length_delimit, length_encodeNat,
      List.length_replicate, B]
    omega
  change (ClosestSizeKRoot.sharedContext _ (n+1) r).length ≤ 30*U^3
  rw [he]
  omega

/- The exact sum the caller charges for preprocessing, excluding the search itself. -/
def preprocessingTime (block : Bool) (m L N B d : ℕ) : ℕ :=
  let r := relativeRadius block d
  PermutationRelativeFamily.time block m L N + ClosestBudgetClock.time d + 3*d+3 +
    PermutationTwoRadiusFilter.time m B r + CountUnaryNat.time m + 100*(B+m+r+1)

def cap (m : ℕ) : ℕ := m*(2*m+1)

def familyClock (m L N : ℕ) : ℕ :=
  11*L+11 + N*(4*L+9+6*cap m + 3*PermutationTableInverse.time m (cap m) +
    PermutationSuccessorSeed.Rotation.time m + 4*PermutationTableCompose.time m (cap m) (cap m) +
    (cap m+1) + 3*L + 3*cap m+6)

private lemma family_le_clock (block : Bool) (m L N : ℕ) :
    PermutationRelativeFamily.time block m L N ≤ familyClock m L N := by
  cases block
  · change 11*L+11 + N*(2*L+3+(2*L+3)+(6*cap m+3)+PermutationTableInverse.time m (cap m)+
      PermutationTableCompose.time m (cap m) (cap m)+(cap m+1)+3*L+3*cap m+6) ≤ _
    unfold familyClock
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    omega
  · change 11*L+11 + N*(2*L+3+(2*L+3)+(6*cap m+3)+PermutationTableInverse.time m (cap m)+
      PermutationSuccessorSeed.Rotation.time m+2*PermutationTableInverse.time m (cap m)+
      4*PermutationTableCompose.time m (cap m) (cap m)+(cap m+1)+3*L+3*cap m+6) ≤ _
    unfold familyClock
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    omega

private lemma familyClock_mono {m L N U : ℕ} (hm : m ≤ U) (hL : L ≤ U) (hN : N ≤ U) :
    familyClock m L N ≤ familyClock U U U := by
  unfold familyClock cap PermutationTableInverse.time PermutationTableInverse.roundTime
    PermutationTableInverse.FindPosition.time PermutationTableInverse.FindPosition.roundTime
    PermutationSuccessorSeed.Rotation.time PermutationIdentityTable.time
    PermutationTableCompose.time PermutationTableCompose.roundTime BoundedBinaryCursor.time
      BoundedBinaryCursor.roundTime
  gcongr

private lemma filter_mono {m B r U : ℕ} (hm : m ≤ U) (hB : B ≤ 7 * U ^ 3) (hr : r ≤ 2 * U) :
    PermutationTwoRadiusFilter.time m B r ≤ PermutationTwoRadiusFilter.time U (7*U^3) (2*U) := by
  unfold PermutationTwoRadiusFilter.time PermutationPaddedDistanceScan.time
    PermutationPaddedDistance.time
    PermutationPaddedDistance.sizedTime PermutationFixedPadding.time
      PermutationRelativeDistance.time
    PermutationIdentityTable.time PermutationTableInverse.time PermutationTableInverse.roundTime
    PermutationTableInverse.FindPosition.time PermutationTableInverse.FindPosition.roundTime
    PermutationTableCompose.time PermutationTableCompose.roundTime PermutationMoveCount.time
    PermutationMoveCount.roundTime PermutationOrbitMinimum.time PermutationOrbitMinimum.roundTime
    BoundedBinaryCursor.time BoundedBinaryCursor.roundTime
  dsimp only
  gcongr

/- A one-variable polynomial with fixed coefficients dominating the requested phase sum. -/
def envelope (U : ℕ) : ℕ := familyClock U U U + ClosestBudgetClock.time U + 3*U+3 +
  PermutationTwoRadiusFilter.time U (7*U^3) (2*U) + CountUnaryNat.time U + 100*(7*U^3 + U + 2*U + 1)

lemma preprocessing_le_envelope (block : Bool) {m L N B d U : ℕ}
    (hm : m ≤ U) (hL : L ≤ U) (hN : N ≤ U) (hB : B ≤ 7 * U ^ 3) (hd : d ≤ U) :
    preprocessingTime block m L N B d ≤ envelope U := by
  have hF := (family_le_clock block m L N).trans (familyClock_mono hm hL hN)
  have hc : ClosestBudgetClock.time d ≤ ClosestBudgetClock.time U := by
    unfold ClosestBudgetClock.time
    gcongr
  have hn : CountUnaryNat.time m ≤ CountUnaryNat.time U := by
    unfold CountUnaryNat.time
    gcongr
  have hr : relativeRadius block d ≤ 2*U := (relativeRadius_le block d).trans (Nat.mul_le_mul_left
    2 hd)
  have hfil := filter_mono hm hB hr
  have hOver : 100*(B+m+relativeRadius block d+1) ≤ 100*(7*U^3+U+2*U+1) := by
    apply Nat.mul_le_mul_left
    omega
  unfold preprocessingTime envelope
  dsimp only
  omega

/- Exact coefficients of the uniform preprocessing envelope. -/
lemma envelope_formula (U : ℕ) : envelope U =
    126*U^7 + 812*U^6 + 714*U^5 + 662*U^4 + 1211*U^3 + 146*U^2 + 416*U + 140 := by
  unfold envelope familyClock cap ClosestBudgetClock.time CountUnaryNat.time
    PermutationTwoRadiusFilter.time PermutationPaddedDistanceScan.time
      PermutationPaddedDistance.time
    PermutationPaddedDistance.sizedTime PermutationFixedPadding.time
      PermutationRelativeDistance.time
    PermutationSuccessorSeed.Rotation.time PermutationIdentityTable.time
    PermutationTableInverse.time PermutationTableInverse.roundTime
    PermutationTableInverse.FindPosition.time PermutationTableInverse.FindPosition.roundTime
    PermutationTableCompose.time PermutationTableCompose.roundTime PermutationMoveCount.time
    PermutationMoveCount.roundTime PermutationOrbitMinimum.time PermutationOrbitMinimum.roundTime
    BoundedBinaryCursor.time BoundedBinaryCursor.roundTime
  ring

/- Scalar monomial form of the preprocessing clock. -/
lemma envelope_le_monomial (U : ℕ) (hU : 1 ≤ U) : envelope U ≤ 4227*U^7 := by
  have hp : ∀ j ≤ 7, U^j ≤ U^7 := fun j hj => Nat.pow_le_pow_right (by omega) hj
  have h₁ : U ≤ U^7 := by simpa only [pow_one] using hp 1 (by decide)
  have h₂ := hp 2 (by decide)
  have h₃ := hp 3 (by decide)
  have h₄ := hp 4 (by decide)
  have h₅ := hp 5 (by decide)
  have h₆ := hp 6 (by decide)
  have h₀ : 1 ≤ U^7 := Nat.pow_pos (by omega)
  rw [envelope_formula]
  omega

/- Uniform bound for the requested relative-input phase sum on canonical nonempty families. -/
theorem preprocessing_time_le (block : Bool) (p : Perm (Fin n)) (qs : List (Perm (Fin n))) (d : ℕ) :
    let L := (PermutationRelativeFamily.familyBits (p :: qs)).length
    let B := (PermutationRelativeFamily.resultBits block p qs).length
    let U := L+d+1
    preprocessingTime block (n+1) L qs.length B d ≤ 4227*U^7 := by
  let L := (PermutationRelativeFamily.familyBits (p :: qs)).length
  let B := (PermutationRelativeFamily.resultBits block p qs).length
  let U := L+d+1
  obtain ⟨hm,hN⟩ := anchored_input_bounds p qs
  have hL : L+1 ≤ U := by dsimp only [U]; omega
  have hm' : n+1 ≤ U := hm.trans hL
  have hL' : L ≤ U := (Nat.le_succ L).trans hL
  have hB : B ≤ 7*U^3 := (result_length_le_cubic block p qs).trans
    (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left hL 3))
  have hd : d ≤ U := by dsimp only [U]; omega
  exact (preprocessing_le_envelope block hm' hL' (hN.trans hL') hB hd).trans
    (envelope_le_monomial U (by dsimp only [U]; omega))

end Cslib.Complexity.ClosestRelativePrepBounds
