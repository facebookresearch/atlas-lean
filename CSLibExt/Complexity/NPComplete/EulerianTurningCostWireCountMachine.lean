/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRingPrefixPipeline
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostSpokeLabelSpec
import CSLibExt.Computability.CookLevin

/-!
# Computing the unary width of the apex network

Each ring of size `m` contributes `m+1` apex ports. Consume a copy of the framed ring-size
list, adding each payload and one additional mark to a unary accumulator. The scan charges
only the lengths of generated size words, not the original variable numbers.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Add the first size and one to the width register at slot 3. -/
noncomputable def addWireCount (l : Fin 4 ↪ K) : Program K Unit :=
  bind (splitFrame (l 0) (l 1) (l 2)) fun _ =>
    bind (move (l 1) (l 3)) (fun _ => pushWord (l 3) [true])

/-- Reading a frame and adding its count consumes only that frame, and restores scratch. -/
theorem addWireCount_run (l : Fin 4 ↪ K) (S : Store K) (m b : ℕ) (ms : List ℕ)
    (h₀ : S (l 0) = ringCountsWord (m :: ms)) (h₁ : S (l 1) = []) (h₂ : S (l 2) = [])
    (h₃ : S (l 3) = cnt true b) :
    Works (addWireCount l) ((S (l 0)).length + m + 4) S
      (some ((), setTwo S (l 0) (l 3) (ringCountsWord ms) (cnt true (b + m + 1)))) := by
  let w := ringCountsWord ms
  let T := setTwo S (l 0) (l 1) w (cnt true m)
  let U := setTwo S (l 0) (l 3) w (cnt true (b + m))
  have ne {i j : Fin 4} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hRead := splitFrame_run (l 0) (l 1) (l 2) (ne (by decide)) (ne (by decide))
    (ne (by decide)) S h₂
  have hUnd : undelimit (S (l 0)) = some (cnt true m, w) :=
    (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mpr h₀
  have hSplit : Works (splitFrame (l 0) (l 1) (l 2)) ((S (l 0)).length + 2) S
      (some ((), T)) := by
    simpa only [hUnd, Option.map_some, h₁, List.append_nil] using hRead
  have ht₁ : T (l 1) = cnt true m := update_self _ _ _
  have ht₃ : T (l 3) = cnt true b := by simp [T, setTwo, h₃]
  have hMove := move_run (l 1) (l 3) (ne (by decide)) T
  rw [ht₁, ht₃] at hMove
  have hm : (cnt true m).reverse ++ cnt true b = cnt true (b + m) := by
    simp only [cnt, List.reverse_replicate, ← List.replicate_add, Nat.add_comm]
  have hU : setTwo T (l 1) (l 3) [] (cnt true (b + m)) = U := by
    unfold T U setTwo
    rw [update_idem, update_comm (ne (show (0 : Fin 4) ≠ 1 by decide)), ← h₁, update_eq_self]
  rw [hm, hU] at hMove
  have hu₃ : U (l 3) = cnt true (b + m) := update_self _ _ _
  have hp := pushWord_run (l 3) [true] U
  rw [hu₃] at hp
  have hWord : [true] ++ cnt true (b + m) = cnt true (b + m + 1) := rfl
  rw [hWord] at hp
  simp only [U, setTwo, update_idem] at hp
  have h := bind_some (q := fun _ => bind (move (l 1) (l 3)) (fun _ => pushWord (l 3) [true]))
    hSplit (bind_some (q := fun _ => pushWord (l 3) [true]) hMove hp)
  refine h.mono ?_
  simp only [cnt, List.length_replicate]
  omega

/-- Check for another complete size frame before taking an iteration. -/
noncomputable def wireCountStep (l : Fin 4 ↪ K) : Program K Bool :=
  bind (empty (l 0)) fun done => if done then pure false else
    bind (addWireCount l) (fun _ => pure true)

/-- Consume a local copy of the size word, leaving only the accumulated network width. -/
noncomputable def wireCountProgram (l : Fin 4 ↪ K) : Program K Unit := iterate (wireCountStep l)

/-- The completed count is exact; the uniform bound includes each full frame-suffix scan. -/
theorem wireCountProgram_run (l : Fin 4 ↪ K) (S : Store K) (ms : List ℕ) (b L : ℕ)
    (h₀ : S (l 0) = ringCountsWord ms) (hL : (S (l 0)).length ≤ L)
    (h₁ : S (l 1) = []) (h₂ : S (l 2) = []) (h₃ : S (l 3) = cnt true b) :
    Works (wireCountProgram l) ((ms.length + 1) * (2 * L + 7)) S
      (some ((), setTwo S (l 0) (l 3) [] (cnt true (b + ms.sum + ms.length)))) := by
  let B := 2 * L + 7
  have ne {i j : Fin 4} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  let next (done : Bool) : Program K Bool := if done then pure false else
    bind (addWireCount l) (fun _ => pure true)
  induction ms generalizing S b with
  | nil =>
    have he : S (l 0) = [] := h₀
    have h : Works (empty (l 0)) 1 S (some (true, S)) := by
      simpa only [he, List.isEmpty_nil] using empty_run (l 0) S
    have hStop : Works (wireCountStep l) 2 S (some (false, S)) :=
      bind_some (q := next) h (pure_run false S)
    have hStore : setTwo S (l 0) (l 3) [] (cnt true (b + ([] : List ℕ).sum +
        ([] : List ℕ).length)) = S := by
      simp only [List.sum_nil, List.length_nil, Nat.add_zero, setTwo]
      rw [← h₃, ← he, update_eq_self, update_eq_self]
    rw [hStore]
    refine (repeat_stop hStop).mono ?_
    simp only [List.length_nil, Nat.zero_add, Nat.one_mul]
    omega
  | cons m ms ih =>
    let T := setTwo S (l 0) (l 3) (ringCountsWord ms) (cnt true (b + m + 1))
    have hLength : (S (l 0)).length = 2 * (m + ms.sum) + (ms.length + 1) := by
      rw [h₀, ringCountsWord_length, List.sum_cons, List.length_cons]
    have hNot : (S (l 0)).isEmpty = false := by
      cases h : S (l 0) with
      | nil => simp only [h, List.length_nil] at hLength; omega
      | cons => rfl
    have hCheck : Works (empty (l 0)) 1 S (some (false, S)) := by
      simpa only [hNot] using empty_run (l 0) S
    have hAdd := addWireCount_run l S m b ms h₀ h₁ h₂ h₃
    have hStep : Works (wireCountStep l) B S (some (true, T)) := by
      have hNext : Works (next false) _ S (some (true, T)) :=
        bind_some (q := fun _ => pure true) hAdd (pure_run true T)
      refine (bind_some (q := next) hCheck hNext).mono ?_
      dsimp only [B]
      omega
    have ht₀ : T (l 0) = ringCountsWord ms := by simp [T, setTwo]
    have htL : (T (l 0)).length ≤ L := by rw [ht₀, ringCountsWord_length]; omega
    have ht₁ : T (l 1) = [] := by simp [T, setTwo, h₁]
    have ht₂ : T (l 2) = [] := by simp [T, setTwo, h₂]
    have ht₃ : T (l 3) = cnt true (b + m + 1) := update_self _ _ _
    have hTail := ih T (b + m + 1) ht₀ htL ht₁ ht₂ ht₃
    have hCount : b + m + 1 + ms.sum + ms.length = b + (m :: ms).sum + (m :: ms).length := by
      simp only [List.sum_cons, List.length_cons]
      omega
    have hStore : setTwo T (l 0) (l 3) [] (cnt true (b + m + 1 + ms.sum + ms.length)) =
        setTwo S (l 0) (l 3) [] (cnt true (b + (m :: ms).sum + (m :: ms).length)) := by
      rw [hCount]
      simp only [T, setTwo]
      rw [update_comm (ne (show (3 : Fin 4) ≠ 0 by decide)), update_idem, update_idem]
    rw [hStore] at hTail
    have h := repeat_more hStep hTail
    refine h.mono ?_
    simp only [List.length_cons, Nat.succ_mul]
    dsimp only [B]
    omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
