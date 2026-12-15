/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRingEdgeLoop

/-!
# Emitting the current ring and advancing the next vertex offset

Once a unary ring size is loaded, emit its ordered edge block and advance the running vertex
number by `3 * size`. The current size is cleared and the driver can load the next frame.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Keep the size at 1, the running vertex offset at 4 and the edge accumulator at 12. -/
def ringTraversalIndices : Fin 11 ↪ Fin 13 where
  toFun i := if i = 0 then 1 else ⟨i.val + 2, by have := i.isLt; omega⟩
  inj' := by decide

/-- Emit one ring using the loaded count then advance the base and clear the count. -/
noncomputable def emitCountedRing (l : Fin 13 ↪ K) : Program K Unit :=
  bind (emitRingEdges (ringTraversalIndices.trans l)) fun _ =>
    bind (scaleAddUnary (l 1) (l 4) (l 7) 3) (fun _ => clear (l 1))

/-- A uniform cost for one ring: its rail and terminal blocks, one base update and cleanup. -/
def countedRingBound (N : ℕ) : ℕ :=
  (N * (3 * (2 * (N * (2 * N + 3) + 6 * N + 5) + 3) + 6 * N + 19) + N + 2) +
    (N * (2 * (2 * (N * (2 * N + 3) + 6 * N + 5) + 3) + 10 * N + 34) + N + 2) + 7 * N + 8

/-- The initial state for the ring emitter, apart from the size/offset and accumulator. -/
def CountedRingReady (l : Fin 13 ↪ K) (S : Store K) : Prop :=
  S (l 1) = [] ∧ S (l 3) = [] ∧ ∀ j : Fin 13, 5 ≤ j.val → j.val < 12 → S (l j) = []

omit [DecidableEq K] in
private theorem reg_ne {i j : Fin 13} (l : Fin 13 ↪ K) (h : i ≠ j) : l i ≠ l j :=
  fun e => h (l.injective e)

/-- The exact state after emitting one whole ring, preserving the unread table, outputting the
canonical edge block, and updating only the running vertex offset. -/
theorem emitCountedRing_run (l : Fin 13 ↪ K) (S : Store K) (b m N : ℕ) (hN : b + 3 * m ≤ N)
    (hb : S (l 4) = cnt true b) (he : CountedRingReady l S) :
    Works (emitCountedRing l) (countedRingBound N) (update S (l 1) (cnt true m))
      (some ((), setTwo S (l 4) (l 12) (cnt true (b + 3 * m))
        ((bitEncode (ringRows b m)).reverse ++ S (l 12)))) := by
  let p := ringTraversalIndices.trans l
  let T := update S (l 1) (cnt true m)
  let w := (bitEncode (ringRows b m)).reverse ++ S (l 12)
  let U := update T (l 12) w
  let V := update U (l 4) (cnt true (3 * m + b))
  have ne {i j : Fin 13} (h : i ≠ j) : l i ≠ l j := reg_ne l h
  have t₀ : T (p 0) = cnt true m := update_self _ _ _
  have t₁ : T (p 1) = [] := (update_of_ne (ne (by decide)) _ _).trans he.2.1
  have t₂ : T (p 2) = cnt true b := (update_of_ne (ne (by decide)) _ _).trans hb
  have t₁₀ : T (p 10) = S (l 12) := update_of_ne (ne (by decide)) _ _
  have hw : RailWorkspace p T := by
    intro j hj hk
    have heq (a : Fin 11) : (ringTraversalIndices a).val = a.val + 2 ∨ a = 0 := by
      by_cases h : a = 0
      · exact Or.inr h
      · exact Or.inl (by simp [ringTraversalIndices, h])
    have hval : (ringTraversalIndices j).val = j.val + 2 := by
      rcases heq j with h | h
      · exact h
      · have hh := congrArg Fin.val h; omega
    have hne : ringTraversalIndices j ≠ 1 := by
      intro h
      have hv := congrArg Fin.val h
      omega
    change update S (l 1) (cnt true m) (l (ringTraversalIndices j)) = []
    rw [update_of_ne (ne hne)]
    exact he.2.2 _ (by omega) (by omega)
  have hRows := emitRingEdges_run p T b m N hN t₀ t₁ t₂ hw
  rw [t₁₀] at hRows
  have hu₁ : U (l 1) = cnt true m := (update_of_ne (ne (by decide)) _ _).trans t₀
  have hu₄ : U (l 4) = cnt true b := (update_of_ne (ne (by decide)) _ _).trans t₂
  have hu₇ : U (l 7) = [] := by simp [U, T, he.2.2 7 (by decide) (by decide)]
  have hAdd := scaleAddUnary_run (l 1) (l 4) (l 7) (ne (by decide)) (ne (by decide))
    (ne (by decide)) 3 U m b hu₁ hu₄ hu₇
  have hv₁ : V (l 1) = cnt true m := (update_of_ne (ne (by decide)) _ _).trans hu₁
  have hVlen : (V (l 1)).length = m := by simp [hv₁, cnt]
  have hClear := clear_run (l 1) V
  have hOut : update V (l 1) [] = setTwo S (l 4) (l 12) (cnt true (b + 3 * m)) w := by
    funext k
    by_cases h1 : k = l 1
    · subst k; simp [setTwo, he.1]
    simp only [V, U, T, setTwo, update_of_ne h1]
    by_cases h4 : k = l 4
    · subst k; simp [Nat.add_comm b]
    simp only [update_of_ne h4]
    by_cases h12 : k = l 12
    · subst k; simp
    simp only [update_of_ne h12, update_of_ne h1, update_of_ne h4]
  rw [hVlen, hOut] at hClear
  have hTail := bind_some (q := fun _ => clear (l 1)) hAdd hClear
  have h := bind_some (q := fun _ => bind (scaleAddUnary (l 1) (l 4) (l 7) 3)
    (fun _ => clear (l 1))) hRows hTail
  refine h.mono ?_
  have hm : m ≤ N := by omega
  have hA := Nat.mul_le_mul_right
    (3 * (2 * (N * (2 * N + 3) + 6 * N + 5) + 3) + 6 * N + 19) hm
  have hB := Nat.mul_le_mul_right
    (2 * (2 * (N * (2 * N + 3) + 6 * N + 5) + 3) + 10 * N + 34) hm
  unfold countedRingBound
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
