/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.CookLevin
import Mathlib.Tactic.FinCases

/-!
# Finite-state scans inside self-delimiting frames

`frameMap step finish q₀` runs the finite-state scan `scan step finish q₀` on the payload of every
frame of a sequence of self-delimiting frames and frames each result again
(`frameMap_frames`). It is itself a finite-state scan, so it takes polynomial time
(`polyFrameMap`), and its own step function can be mapped over a second level of frames.
`framesFlag` tests whether a bit string is a sequence of complete frames, and `frameMarks` emits
one bit per complete frame; both are given by their step functions, so that they can run inside
`frameMap`.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.FrameMap

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan

variable {Q : Type}

/-- The payload part of a self-delimiting frame: each bit `b` becomes `true, b`. -/
def dbl (c : List Bool) : List Bool := c.flatMap fun b => [true, b]

theorem delimit_append (c s : List Bool) : delimit (c ++ s) = dbl c ++ delimit s := by
  induction c with
  | nil => rfl
  | cons b c ih => simp [delimit, dbl, ih]

/-- The step of `frameMap`: the Boolean records that a payload bit is due, and the payload bits
are fed to the inner scan, whose output is written as payload bits; the end of a frame writes
the inner scan's final output, closes the frame and restarts the inner scan at `q₀`. -/
def frameStep (step : Q → Bool → Q × List Bool) (finish : Q → List Bool) (q₀ : Q) :
    Bool × Q → Bool → (Bool × Q) × List Bool
  | (true, q), b => ((false, (step q b).1), dbl (step q b).2)
  | (false, q), true => ((true, q), [])
  | (false, q), false => ((false, q₀), delimit (finish q))

/-- Run `scan step finish q₀` on the payload of every frame and frame each result. -/
def frameMap (step : Q → Bool → Q × List Bool) (finish : Q → List Bool) (q₀ : Q) :
    List Bool → List Bool :=
  scan (frameStep step finish q₀) (fun _ => []) (false, q₀)

private theorem frameMap_frame (step : Q → Bool → Q × List Bool) (finish : Q → List Bool)
    (q₀ : Q) (p r : List Bool) (q : Q) :
    scan (frameStep step finish q₀) (fun _ => []) (false, q) (delimit p ++ r) =
      delimit (scan step finish q p) ++ frameMap step finish q₀ r := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [delimit, List.cons_append, scan, frameStep, List.nil_append]
    rw [ih, ← List.append_assoc, ← delimit_append]

/-- **Mapping a scan over frames.** On a sequence of complete frames with payloads
$p_1, \dots, p_n$, `frameMap step finish q₀` outputs the sequence of frames with payloads
`scan step finish q₀` applied to $p_1, \dots, p_n$. -/
theorem frameMap_frames (step : Q → Bool → Q × List Bool) (finish : Q → List Bool) (q₀ : Q)
    (ps : List (List Bool)) :
    frameMap step finish q₀ (ps.map delimit).flatten =
      (ps.map fun p => delimit (scan step finish q₀ p)).flatten := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons]
    rw [frameMap, frameMap_frame, ih]

/-- **Mapping a finite-state scan over frames takes polynomial time.** -/
theorem polyFrameMap [Finite Q] (step : Q → Bool → Q × List Bool) (finish : Q → List Bool)
    (q₀ : Q) : IsPolyTime (frameMap step finish q₀) :=
  polyScan _ _ _

/-! ### Testing framing and counting frames -/

/-- The step of the framing test: state `0` is a frame boundary, `1` follows a payload bit, and
`2` expects a payload bit. -/
def framesStep (q : Fin 3) (b : Bool) : Fin 3 × List Bool :=
  (if q = 2 then 1 else if b then 2 else 0, [])

/-- The final output of the framing test: empty at a frame boundary, `[false]` otherwise. -/
def framesFinish (q : Fin 3) : List Bool := if q = 0 then [] else [false]

/-- The framing test: `[]` on a sequence of complete frames and `[false]` otherwise
(`framesFlag_eq`). -/
def framesFlag : List Bool → List Bool := scan framesStep framesFinish 0

private theorem framesFlag_frame (p r : List Bool) (q : Fin 3) (hq : q ≠ 2) :
    scan framesStep framesFinish q (delimit p ++ r) = framesFlag r := by
  induction p generalizing q with
  | nil => simp [delimit, scan, framesStep, hq, framesFlag]
  | cons b p ih =>
    simpa [delimit, scan, framesStep, hq] using ih 1 (by decide)

private theorem framesFlag_bad (x : List Bool) (h : undelimit x = none) (q : Fin 3)
    (hq : q ≠ 2) (hne : q = 0 → x ≠ []) : scan framesStep framesFinish q x = [false] := by
  induction x using undelimit.induct generalizing q with
  | case1 r => simp [undelimit] at h
  | case2 b r ih =>
    have hr : undelimit r = none := by simpa [undelimit] using h
    simpa [scan, framesStep, hq] using ih hr 1 (by decide) (fun h => absurd h (by decide))
  | case3 x h₁ h₂ =>
    have hx : x = [] ∨ x = [true] := by
      cases x with
      | nil => simp
      | cons b xs => cases b <;> cases xs <;> simp_all
    rcases hx with rfl | rfl
    · fin_cases q <;> simp_all [scan, framesFinish]
    · simp [scan, framesStep, hq, framesFinish]

/-- A nonempty bit string without a complete first frame is no sequence of frames. -/
theorem undelimitBlocks_of_undelimit_none {x : List Bool} (hx : x ≠ []) (h : undelimit x = none) :
    undelimitBlocks x = none := by
  cases x with
  | nil => exact absurd rfl hx
  | cons b x =>
    unfold undelimitBlocks
    simp [undelimitBlocksAux, h]

/-- **The framing test.** `framesFlag x` is `[]` when `x` is a sequence of complete frames and
`[false]` otherwise. -/
theorem framesFlag_eq (x : List Bool) :
    framesFlag x = if (undelimitBlocks x).isSome then [] else [false] := by
  induction h : x.length using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    cases x with
    | nil => rfl
    | cons b x =>
      cases hu : undelimit (b :: x) with
      | none =>
        rw [undelimitBlocks_of_undelimit_none (by simp) hu]
        exact framesFlag_bad _ hu 0 (by decide) (by simp)
      | some pr =>
        obtain ⟨p, r⟩ := pr
        have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
        rw [he, framesFlag, framesFlag_frame _ _ _ (by decide), blocks_delimit]
        have hr : r.length < n := by
          rw [← h, he, List.length_append, length_delimit]; omega
        rw [ih _ hr r rfl]
        cases undelimitBlocks r <;> rfl

/-- The step of the frame marker: the state records that a payload bit is due, and each frame
end writes one `true`. -/
def marksStep : Bool → Bool → Bool × List Bool
  | true, _ => (false, [])
  | false, true => (true, [])
  | false, false => (false, [true])

/-- One `true` per complete frame. -/
def frameMarks : List Bool → List Bool := scan marksStep (fun _ => []) false

/-- **Counting frames.** On a sequence of $n$ complete frames, `frameMarks` outputs $n$ bits
`true`. -/
theorem frameMarks_frames (ps : List (List Bool)) :
    frameMarks (ps.map delimit).flatten = List.replicate ps.length true := by
  have one (p r : List Bool) : frameMarks (delimit p ++ r) = true :: frameMarks r := by
    induction p with
    | nil => rfl
    | cons b p ih => simpa [frameMarks, delimit, scan, marksStep] using ih
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [one, ih, List.replicate_succ]

end Cslib.Complexity.PolynomialEncoding.FrameMap
