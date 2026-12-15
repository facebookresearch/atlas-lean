/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostSwitchWordSpec
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackReadFields
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnarySubtract

/-!
# Reading one switch record for the gap traversal

The schedule stores one-based wire counts. Decode two finite frames, then remove the leading
count mark from each to produce the zero-based indices read by the endpoint machines.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The unframed one-based lookup fields of all switch pairs. -/
def switchPayloads {n : ℕ} (ps : List (Fin n × Fin n)) : List (List Bool) :=
  ps.flatMap fun p => [cnt true (p.1.val + 1), cnt true (p.2.val + 1)]

/-- Framing the switch payloads recovers exactly the generated forward schedule word. -/
theorem switchPayloads_word {n : ℕ} (ps : List (Fin n × Fin n)) :
    (switchPayloads ps).flatMap delimit = switchRecordsWord ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (delimit (cnt true (p.1.val + 1)) ++
      (delimit (cnt true (p.2.val + 1)) ++ (switchPayloads ps).flatMap delimit)) = _
    rw [ih]
    change _ = switchPairWord p.1.val p.2.val ++ switchRecordsWord ps
    simp only [switchPairWord, List.append_assoc]

/-- Read a complete pair from slot 0, storing the converted indices in slots 1 and 2. -/
noncomputable def readSwitchPair (l : Fin 4 ↪ K) : Program K Unit :=
  bind (readFrameFields (l 0) (l 3) [l 1, l 2]) fun _ =>
    bind (decrementUnary (l 1)) (fun _ => decrementUnary (l 2))

/-- One switch-record read retains the exact suffix and restores the framing workspace. -/
theorem readSwitchPair_run (l : Fin 4 ↪ K) (S : Store K) {n : ℕ} (p : Fin n × Fin n)
    (ps : List (Fin n × Fin n)) (L : ℕ) (h₀ : S (l 0) = switchRecordsWord (p :: ps))
    (hL : (S (l 0)).length ≤ L) (h₁ : S (l 1) = []) (h₂ : S (l 2) = []) (h₃ : S (l 3) = []) :
    Works (readSwitchPair l) (2 * L + 9) S
      (some ((), setTwo (update S (l 0) (switchRecordsWord ps)) (l 1) (l 2)
        (cnt true p.1.val) (cnt true p.2.val))) := by
  let a := p.1.val
  let b := p.2.val
  let U := update S (l 0) (switchRecordsWord ps)
  let T := setTwo U (l 1) (l 2) (cnt true (a + 1)) (cnt true (b + 1))
  let V := setTwo U (l 1) (l 2) (cnt true a) (cnt true (b + 1))
  have ne {i j : Fin 4} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hAvail : ∀ k ∈ [l 1, l 2], S k = [] := by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> assumption
  have hWord : S (l 0) = ([cnt true (a + 1), cnt true (b + 1)] ++ switchPayloads ps).flatMap
      delimit := by
    rw [h₀, ← switchPayloads_word (p :: ps)]
    rfl
  have hRead := readFrameFields_run (l 0) (l 3) [l 1, l 2] S
    [cnt true (a + 1), cnt true (b + 1)] (switchPayloads ps) L (ne (by decide))
    (by simp) (by simp) (by simp) rfl hWord hL hAvail h₃
  rw [switchPayloads_word] at hRead
  have ht₁ : T (l 1) = cnt true (a + 1) := by simp [T, setTwo]
  have hA := decrementUnary_run (l 1) T (a + 1) ht₁
  have hv₂ : V (l 2) = cnt true (b + 1) := update_self _ _ _
  have hB := decrementUnary_run (l 2) V (b + 1) hv₂
  rw [Nat.add_sub_cancel] at hA hB
  have hStore : update T (l 1) (cnt true a) = V := by
    simp only [V, T, setTwo]
    rw [update_comm (ne (show (2 : Fin 4) ≠ 1 by decide)), update_idem]
  rw [hStore] at hA
  simp only [V, U, setTwo, update_idem] at hB
  have hRun := bind_some (q := fun _ => bind (decrementUnary (l 1)) (fun _ => decrementUnary (l 2)))
    hRead (bind_some (q := fun _ => decrementUnary (l 2)) hA hB)
  exact hRun.mono (by simp only [List.length_cons, List.length_nil]; omega)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
