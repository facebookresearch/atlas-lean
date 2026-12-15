/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackSuffixCountRun
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryScale
import CSLibExt.Computability.Complexity.PolynomialEncoding.StackDedupStepRun

/-!
# Computing a variable's ring size from its occurrences

Copy the read-only occurrence table and compare its raw words to the selected name. If `r`
words match, a bounded unary count yields the ring size `2*r+1`. No counter is the numeric value
encoded by the selected name. The original table and query are preserved for later use.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Promote the unary occurrence count in slot 7 to the ring size in slot 11. -/
noncomputable def promoteRingCount (l : Fin 12 ↪ K) : Program K Unit :=
  bind (scaleAddUnary (l 7) (l 11) (l 10) 2) fun _ =>
    bind (pushWord (l 11) [true]) fun _ => clear (l 7)

/-- Count the occurrences of the raw name in slot 1 in the read-only table in slot 0, using
slots 4–10 for the copy and scan. The unary ring size is written to slot 11. -/
noncomputable def countRingSize (l : Fin 12 ↪ K) : Program K Unit :=
  let p := (Fin.castLEEmb (by decide : 11 ≤ 12)).trans l
  bind (bind (copy (l 0) (l 4) (l 10))
    (fun _ => countFramedMatches (suffixCountLayout p))) (fun _ => promoteRingCount l)

omit [DecidableEq K] in
private theorem reg_ne {i j : Fin 12} (l : Fin 12 ↪ K) (h : i ≠ j) : l i ≠ l j :=
  fun e => h (l.injective e)

/-- The arithmetic finishing phase returns the exact ring size and restores the count scratch. -/
theorem promoteRingCount_run (l : Fin 12 ↪ K) (S : Store K) (r : ℕ)
    (h₇ : S (l 7) = []) (h₁₀ : S (l 10) = []) (h₁₁ : S (l 11) = []) :
    Works (promoteRingCount l) (5 * r + 7) (update S (l 7) (cnt true r))
      (some ((), update S (l 11) (cnt true (2 * r + 1)))) := by
  let T := update S (l 7) (cnt true r)
  let U := update T (l 11) (cnt true (2 * r))
  let V := update T (l 11) (cnt true (2 * r + 1))
  have ne {i j : Fin 12} (h : i ≠ j) : l i ≠ l j := reg_ne l h
  have hT7 : T (l 7) = cnt true r := update_self _ _ _
  have hT10 : T (l 10) = [] := (update_of_ne (ne (by decide)) _ _).trans h₁₀
  have hT11 : T (l 11) = [] := (update_of_ne (ne (by decide)) _ _).trans h₁₁
  have hMul : Works (scaleAddUnary (l 7) (l 11) (l 10) 2) (2 * (2 * r + 2) + 1) T
      (some ((), U)) := by
    simpa only [Nat.add_zero] using scaleAddUnary_run (l 7) (l 11) (l 10)
      (ne (by decide)) (ne (by decide)) (ne (by decide)) 2 T r 0 hT7 hT11 hT10
  have hU11 : U (l 11) = cnt true (2 * r) := update_self _ _ _
  have hPush : Works (pushWord (l 11) [true]) 1 U (some ((), V)) := by
    have hp := pushWord_run (l 11) [true] U
    rw [hU11] at hp
    change Works (pushWord (l 11) [true]) 1 U
      (some ((), update U (l 11) (cnt true (2 * r + 1)))) at hp
    simpa only [U, V, update_idem] using hp
  have hV7 : V (l 7) = cnt true r := (update_of_ne (ne (by decide)) _ _).trans hT7
  have hVLen : (V (l 7)).length = r := by simp [hV7, cnt]
  have hStore : update V (l 7) [] = update S (l 11) (cnt true (2 * r + 1)) := by
    funext k
    by_cases hk : k = l 7
    · subst k; simp [h₇]
    simp only [V, T, update_of_ne hk]
    by_cases h : k = l 11
    · subst k; simp
    · rw [update_of_ne h, update_of_ne h, update_of_ne hk]
  have hClear := clear_run (l 7) V
  rw [hVLen, hStore] at hClear
  have hLast := bind_some (q := fun _ => clear (l 7)) hPush hClear
  have hNext := bind_some (q := fun _ => bind (pushWord (l 11) [true])
    (fun _ => clear (l 7))) hMul hLast
  exact hNext.mono (by omega)

/-- The exact ring-size label is found in polynomial time in the encoded table size. The
occurrence scan and affine count computation are both actual machine instructions. -/
theorem countRingSize_run (l : Fin 12 ↪ K) (S : Store K) (xs : List (List Bool))
    (q : List Bool) (N : ℕ) (h₀ : S (l 0) = xs.flatMap delimit) (hN : (S (l 0)).length ≤ N)
    (h₁ : S (l 1) = q) (he : ∀ i : Fin 12, 4 ≤ i.val → S (l i) = []) :
    Works (countRingSize l) ((N + 1) * (5 * N + 12) + 7 * N + 9) S
      (some ((), update S (l 11) (cnt true (2 * numWordMatches q xs + 1)))) := by
  let p := (Fin.castLEEmb (by decide : 11 ≤ 12)).trans l
  have hf (i : Fin 11) (hi : 4 ≤ i.val) : S (p i) = [] := he _ hi
  have hc := dedupSuffixCount_run p S xs q N h₀ hN h₁ hf
  have hpost := promoteRingCount_run l S (numWordMatches q xs)
    (he 7 (by decide)) (he 10 (by decide)) (he 11 (by decide))
  have h := bind_some (q := fun _ => promoteRingCount l) hc hpost
  refine h.mono ?_
  have hxs : xs.length ≤ N := by
    have h := frameCount_le xs
    rw [h₀] at hN
    exact h.trans hN
  have hnum : numWordMatches q xs ≤ N := (List.length_filter_le _ _).trans hxs
  have hb := Nat.mul_le_mul_right (5 * N + 12) (Nat.add_le_add_right hxs 1)
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
