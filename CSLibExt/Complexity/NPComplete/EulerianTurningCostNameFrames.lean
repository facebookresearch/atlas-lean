/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrames
public import MathlibExt.Computability.BinaryNatEncoding
import CSLibExt.Computability.CookLevin

/-!
# Extracting the name frame from a literal payload

Project the raw binary variable name out of the encoded literal, dropping its one-bit sign,
and produce a canonical single name frame. A scan can concatenate these frames to obtain
an occurrence list for a prepared formula, without interpreting any raw name as a count.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Replace a raw literal in slot 0 with its canonical name frame using slots 1–3 as scratch. -/
noncomputable def extractNameFrame (l : Fin 4 ↪ K) : Program K Unit :=
  bind (splitFrame (l 0) (l 1) (l 2)) fun _ => bind (clear (l 0)) fun _ =>
    bind (frame (l 1) (l 3)) fun _ => move (l 3) (l 0)

/-- Extracting a name frame runs in linear time in the input literal's canonical bit length;
its sign is discarded and the three scratch stacks are restored. -/
theorem extractNameFrame_run (l : Fin 4 ↪ K) (S : Store K) (a : ℕ) (b : Bool)
    (h₀ : S (l 0) = bitEncode (a, b)) (h₁ : S (l 1) = []) (h₂ : S (l 2) = [])
    (h₃ : S (l 3) = []) :
    Works (extractNameFrame l) (4 * (S (l 0)).length + 10) S
      (some ((), update S (l 0) (delimit (encodeNat a)))) := by
  have hn {i j : Fin 4} (h : i ≠ j) : l i ≠ l j := fun he => h (l.injective he)
  have hword : S (l 0) = delimit (encodeNat a) ++ [b] := h₀
  have hread : undelimit (S (l 0)) = some (encodeNat a, [b]) :=
    (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mpr hword
  let T := setTwo S (l 0) (l 1) [b] (encodeNat a)
  let U := update T (l 0) []
  let V := setTwo U (l 1) (l 3) [] ((delimit (U (l 1))).reverse ++ U (l 3))
  have hs : Works (splitFrame (l 0) (l 1) (l 2)) ((S (l 0)).length + 2) S (some ((), T)) := by
    have h := splitFrame_run (l 0) (l 1) (l 2) (hn (by decide)) (hn (by decide))
      (hn (by decide)) S h₂
    simpa [T, hread, h₁] using h
  have hc := clear_run (l 0) T
  have hf := frame_run (l 1) (l 3) (hn (by decide)) U
  have hm := move_run (l 3) (l 0) (hn (by decide)) V
  have hu₁ : U (l 1) = encodeNat a := by simp [U, T, setTwo]
  have hu₃ : U (l 3) = [] := by simp [U, T, setTwo, h₃]
  have hv₃ : V (l 3) = (delimit (encodeNat a)).reverse := by simp [V, setTwo, hu₁, hu₃]
  have hv₀ : V (l 0) = [] := by simp [V, U, setTwo]
  have ht₀ : T (l 0) = [b] := by simp [T, setTwo]
  rw [hv₃, hv₀, List.reverse_reverse, List.append_nil] at hm
  have hfinal : setTwo V (l 3) (l 0) [] (delimit (encodeNat a)) =
      update S (l 0) (delimit (encodeNat a)) := by
    funext k
    by_cases hk0 : k = l 0
    · subst k; simp [setTwo]
    rw [setTwo, update_of_ne hk0, update_of_ne hk0]
    by_cases hk3 : k = l 3
    · subst k; simp [h₃]
    rw [update_of_ne hk3]
    unfold V setTwo
    rw [update_of_ne hk3]
    by_cases hk1 : k = l 1
    · subst k; simp [h₁]
    · rw [update_of_ne hk1]
      simp only [U, T, setTwo, update_of_ne hk0, update_of_ne hk1]
  rw [hfinal] at hm
  unfold extractNameFrame
  refine (bind_some hs (bind_some hc (bind_some hf hm))).mono ?_
  rw [ht₀, hu₁, List.length_reverse, length_delimit]
  have hl : (encodeNat a).length ≤ (S (l 0)).length := by
    rw [hword, List.length_append, length_delimit]
    omega
  simp only [List.length_cons, List.length_nil]
  omega

/-- Read a raw canonical literal, retaining its binary name and returning its sign. -/
noncomputable def readRawLiteral (l : Fin 3 ↪ K) : Program K Bool :=
  bind (splitFrame (l 0) (l 1) (l 2)) fun _ =>
    bind (pop (l 0)) fun tag => tag.elim fail pure

/-- The input is consumed and its original binary name and sign are recovered exactly. -/
theorem readRawLiteral_run (l : Fin 3 ↪ K) (S : Store K) (a : ℕ) (b : Bool)
    (h₀ : S (l 0) = bitEncode (a, b)) (h₁ : S (l 1) = []) (h₂ : S (l 2) = []) :
    Works (readRawLiteral l) ((S (l 0)).length + 4) S
      (some (b, setTwo S (l 0) (l 1) [] (encodeNat a))) := by
  have ne {i j : Fin 3} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  let T := setTwo S (l 0) (l 1) [b] (encodeNat a)
  let U := setTwo S (l 0) (l 1) [] (encodeNat a)
  have h := splitFrame_run (l 0) (l 1) (l 2) (ne (by decide)) (ne (by decide)) (ne (by decide)) S h₂
  have hd : undelimit (S (l 0)) = some (encodeNat a, [b]) :=
    (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mpr h₀
  have hs : Works (splitFrame (l 0) (l 1) (l 2)) ((S (l 0)).length + 2) S (some ((), T)) := by
    simpa only [hd, Option.map_some, h₁, List.append_nil] using h
  have ht : T (l 0) = [b] := by simp [T, setTwo]
  have he : update T (l 0) [] = U := by
    simp only [T, U, setTwo]
    rw [update_comm (ne (show (1 : Fin 3) ≠ 0 by decide)), update_idem]
  have hp : Works (pop (l 0)) 1 T (some (some b, U)) := by
    simpa only [ht, List.head?_cons, List.tail_cons, he] using pop_run (l 0) T
  have hb := bind_some (q := fun tag : Option Bool => tag.elim fail pure) hp (pure_run b U)
  have hr := bind_some (q := fun _ => bind (pop (l 0)) (fun tag => tag.elim fail pure)) hs hb
  exact hr.mono (by omega)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
