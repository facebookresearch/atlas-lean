/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestSizeTrialStatic

@[expose] public section

/-! # Polynomial overhead of one lazy enumeration, apart from its leaf clock and visit cap -/

namespace Cslib.Complexity.ClosestSizeTrial

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open MetaMathlibExt.TM2Composition (pushBound)
open MetaMathlibExt.BinaryNatEncoding (length_encodeNat)
open ClosestLazyEnum (payloadBound frameBound localBound)

set_option autoImplicit false

/- A simple common size parameter, including the binary length of the opaque data. -/
def size (ctx : List Bool) (k : ℕ) : ℕ := k + ctx.length + 1

/- A quadratic cap for the wire length over the whole degree-`k` trial. -/
theorem payload_le (ctx : List Bool) (k : ℕ) : payloadBound k ctx ≤ 20 * (size ctx k)^2 := by
  let S := size ctx k
  have hs : 1 ≤ S := by unfold S size; omega
  have hk : k ≤ S := by unfold S size; omega
  have hc : ctx.length ≤ S := by unfold S size; omega
  have hs₂ : S ≤ S^2 := le_self_pow hs (by decide)
  have hsz : k.size ≤ k := Nat.size_le.mpr (Nat.lt_two_pow_self (n := k))
  have hlabels : (bitEncode (List.range k)).length ≤ k * (2 * k.size + 1) := by
    simpa only [List.length_range] using PolynomialEncoding.list_nat_encode_length_le
      (List.range k) k.size (fun j hj => Nat.size_le_size (List.mem_range.mp hj).le)
  have hlin : 2 * k.size + 3 * k + 2 * ctx.length + 5 ≤ 5 * S := by
    unfold S size
    omega
  have hm : k * (2 * k.size + 1) ≤ 3 * S^2 := by
    calc
      _ ≤ S * (3 * S) := Nat.mul_le_mul hk (by omega)
      _ = _ := by ring
  unfold payloadBound ClosestLazyEnum.context ClosestLazyEnum.slotsBound
  simp only [List.length_append, length_delimit, List.length_replicate, length_encodeNat]
  change _ ≤ 20 * S^2
  omega

private theorem visit_overhead {ctx : List Bool} {k U : ℕ} :
    DepthFirst.visitTime (payloadBound k ctx) (frameBound k ctx) (localBound k ctx U) ≤
      22000000 * (size ctx k)^6 + U := by
  let S := size ctx k
  let B := payloadBound k ctx
  have hB : B ≤ 20 * S^2 := payload_le ctx k
  have hS : 1 ≤ S := by unfold S size; omega
  have hk : k ≤ S := by unfold S size; omega
  have hp (i : ℕ) (hi : i ≤ 6) : S^i ≤ S^6 := Nat.pow_le_pow_right (by omega) hi
  have h₂ := hp 2 (by decide)
  have h₄ := hp 4 (by decide)
  have h₀ : 1 ≤ S^6 := Nat.pow_pos (by omega)
  have hS₂ : 1 ≤ S^2 := Nat.pow_pos (by omega)
  have hF : frameBound k ctx ≤ 41 * S^4 := by
    unfold frameBound
    change (k * k) * (2 * B + 1) ≤ _
    calc
      _ ≤ (S * S) * (41 * S^2) := Nat.mul_le_mul (Nat.mul_le_mul hk hk) (by omega)
      _ = _ := by ring
  have hC : (2 * B + 2)^3 ≤ 74088 * S^6 := by
    calc
      _ ≤ (42 * S^2)^3 := Nat.pow_le_pow_left (by omega) 3
      _ = _ := by ring
  unfold DepthFirst.visitTime localBound
  dsimp only
  change 2 * B + 2 * frameBound k ctx + (8 * B + 27 + 270 * (2 * B + 2)^3 +
    frameBound k ctx + U) + 6 ≤ 22000000 * S^6 + U
  omega

private theorem host_arithmetic {J A : Type} [DecidableEq J] [DecidableEq A] [Fintype J] [Fintype A]
    (C : DepthFirst.Component J A) {I B F L S U N : ℕ} (hS : 1 ≤ S) (hN : 1 ≤ N)
    (hI : I ≤ 41 * S ^ 2) (hT : DepthFirst.visitTime B F L ≤ 22000000 * S ^ 6 + U) :
    C.haltTime I B F L N ≤
      ((pushBound C.machine + 1) * (22000001 * S^6 + U) + 43 * S^6) * N := by
  let T := DepthFirst.visitTime B F L
  let p := pushBound C.machine
  have h₆ : 1 ≤ S^6 := Nat.pow_pos (by omega)
  have hl : S^2 ≤ S^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have hs : N * T + 1 ≤ (22000001 * S^6 + U) * N := by
    calc
      _ ≤ N * (22000000 * S^6 + U) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hT) _
      _ ≤ N * (22000000 * S^6 + U) + N * S^6 := Nat.add_le_add_left
        (Nat.mul_le_mul hN h₆) _
      _ = _ := by ring
  have hi : I + 2 ≤ 43 * S^6 * N :=
    (show I + 2 ≤ 43 * S^6 by omega).trans
      (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (43 * S^6) hN)
  unfold DepthFirst.Component.haltTime
  change N * T + 1 + (I + p * (N * T + 1)) + 2 ≤ _
  calc
    _ = (p + 1) * (N * T + 1) + (I + 2) := by ring
    _ ≤ (p + 1) * ((22000001 * S^6 + U) * N) + 43 * S^6 * N :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hs) hi
    _ = _ := by change _ = ((p + 1) * (22000001 * S^6 + U) + 43 * S^6) * N; ring

variable {I B : Type} [DecidableEq I] [DecidableEq B] [Fintype I] [Fintype B]
  (P : ClosestLazyEnum.CompleteLeaf I B)

/- The fixed-degree enumerator charges one polynomial and one uniform leaf clock per visit. -/
theorem dfsTime_le (ctx : List Bool) (k U : ℕ) :
    dfsTime P ctx k U ≤
      ((pushBound (ClosestLazyEnum.component P).machine + 1) * (22000001 * (size ctx k) ^ 6 + U) +
        43 * (size ctx k) ^ 6) * (k * k + 1) ^ k := by
  have hI : (rootWord ctx k).length ≤ 41 * (size ctx k)^2 := by
    have h := (ClosestLazyEnum.wire_length_le ctx (rootNode k) (by rfl)).trans (payload_le ctx k)
    have hS : 1 ≤ (size ctx k)^2 := Nat.pow_pos (by unfold size; omega)
    simp only [rootWord, DepthFirst.frames_cons, DepthFirst.frames_nil, List.append_nil,
      length_delimit]
    omega
  have hS : 1 ≤ size ctx k := by unfold size; omega
  have hN : 1 ≤ (k*k+1)^k := Nat.pow_pos (by omega)
  exact host_arithmetic (ClosestLazyEnum.component P) hS hN hI
    (visit_overhead (ctx := ctx) (k := k) (U := U))

/- The actual finite enumeration host does not depend on the semantic leaf parameters. -/
theorem enum_machine_static {n : ℕ} (rad : ℕ) (qs : List (Equiv.Perm (Fin n)))
    (hqs : ∀ q ∈ qs, PermutationConsensus.ClosestSearch.moveCount q ≤ 2 * rad) (b : Bool) :
    (ClosestLazyEnum.component (CompletePatternCall.component rad qs hqs b)).machine =
      (ClosestLazyEnum.component
        (CompletePatternCall.component (n := 0) 0 [] (by simp) b)).machine :=
  rfl

/- Input-independent push coefficient for the static enumerator at the chosen metric. -/
noncomputable def staticPush (b : Bool) : ℕ :=
  pushBound (ClosestLazyEnum.component
    (CompletePatternCall.component (n := 0) 0 [] (by simp) b)).machine + 1

/- The fully static trial bound, with the uniform concrete leaf time kept explicit. -/
noncomputable def staticBound (b : Bool) (target : List Bool) (n k rad U : ℕ) : ℕ :=
  let S := size (ClosestSizeKRoot.leafContext target n k rad) k
  350 * (ClosestSizeKRoot.wireSize target n k rad) ^ 2 +
    (staticPush b * (22000001 * S ^ 6 + U) + 43 * S ^ 6) * (k * k + 1) ^ k + 3

open PermutationConsensus.ClosestSearch in
/- The concrete fixed-code call at any canonical size, charged by an explicit polynomial plus
its uniform leaf time, in each of at most `(k * k + 1) ^ k` visits. -/
theorem static_run_bounded {n : ℕ} (b : Bool) (rad k U : ℕ) (qs : List (Equiv.Perm (Fin n)))
    (hk : k ≤ 2 * rad) (hqs : ∀ q ∈ qs, moveCount q ≤ 2 * rad)
    (time_le : ∀ row : List (Fin k), row.length = k →
      CompletePatternCall.time b k rad qs (bitEncode (row.map Fin.val)) ≤ U) :
    let T := staticTrial b
    let ctx := ClosestSizeKRoot.sharedContext (targetWord qs) n rad
    let answer := enumSearch (leafTest b rad qs) k (rootNode k).2
    RunLe T.prog (staticBound b (targetWord qs) n k rad U)
      ⟨some T.entry, T.initial, T.input ctx k⟩
      ⟨some (T.exit answer), false, T.input ctx k⟩ := by
  have hi := dfsTime_le (CompletePatternCall.component rad qs hqs b)
    (ClosestSizeKRoot.leafContext (targetWord qs) n k rad) k U
  have he : pushBound (ClosestLazyEnum.component
      (CompletePatternCall.component rad qs hqs b)).machine + 1 = staticPush b := rfl
  rw [he] at hi
  exact (static_run b rad k U qs hk hqs time_le).mono
    (Nat.add_le_add_right (Nat.add_le_add_left hi _) _)

end Cslib.Complexity.ClosestSizeTrial
