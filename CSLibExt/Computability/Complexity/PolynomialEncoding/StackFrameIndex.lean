/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrames
import CSLibExt.Computability.CookLevin

/-!
# Looking up a framed list element on the stack machine

A physical unary index bounds the number of frames consumed. The routine does
not decode a binary number to a number of iterations. Only the selected frame's
payload and remaining input survive; a missing or malformed frame fails.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Select the indexed delimiter frame.**
Take the payload and remaining word after skipping `n` delimiter frames.

Source: introduced here. -/
def indexedFrame : ℕ → List Bool → Option (List Bool × List Bool)
  | 0, word => undelimit word
  | n + 1, word => (undelimit word).bind (fun p => indexedFrame n p.2)

-- After reading a frame, discard it and continue if a counter bit was consumed; otherwise retain
-- the selected frame and stop.
noncomputable def indexFinish (dst : K) (remaining : Option Bool) : Program K Bool :=
  if remaining.isSome then bind (clear dst) (fun _ => pure true) else pure false

-- Read one frame and consume one counter bit before deciding to continue or stop.
noncomputable def indexStep (src dst counter tmp : K) : Program K Bool :=
  bind (pop counter) fun remaining =>
    bind (splitFrame src dst tmp) fun _ => indexFinish dst remaining

/-- **Look up a binary frame with a unary index.**
Execute the framed-list lookup with the index on a unary counter stack.

Source: introduced here. -/
noncomputable def indexFrame (src dst counter tmp : K) : Program K Unit :=
  iterate (indexStep src dst counter tmp)

private theorem undelimit_lengths {word payload rest : List Bool}
    (h : undelimit word = some (payload, rest)) :
    payload.length ≤ word.length ∧ rest.length ≤ word.length := by
  have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h
  rw [he, List.length_append, length_delimit]
  omega

private theorem indexStep_run (a b c t : K) (hd : Distinct4 a b c t) (S : Store K)
    (hb : S b = []) (ht : S t = []) :
    Works (indexStep a b c t) (2 * (S a).length + 7) S
      ((undelimit (S a)).map fun (p, r) =>
        let T := setTwo (update S c (S c).tail) a b r p
        if (S c).isEmpty then (false, T) else (true, update T b [])) := by
  let U := update S c (S c).tail
  have hu_a : U a = S a := by simp [U, hd.ata]
  have hu_b : U b = [] := by simp [U, hd.bta, hb]
  have hu_t : U t = [] := by simp [U, hd.tatb.symm, ht]
  have hpop := pop_run c S
  have hread := splitFrame_run a b t hd.ab hd.atb hd.btb U hu_t
  rw [hu_a, hu_b] at hread
  unfold indexStep
  let cont (remaining : Option Bool) : Program K Bool :=
    bind (splitFrame a b t) fun _ => indexFinish b remaining
  change Works (bind (pop c) cont) _ S _
  cases he : undelimit (S a) with
  | none =>
    have hn : Works (splitFrame a b t) ((S a).length + 2) U none := by
      simpa only [he, Option.map_none] using hread
    have h := bind_some (q := cont) hpop
      (bind_none (q := fun _ : Unit => indexFinish b (S c).head?) hn)
    exact h.mono (by omega)
  | some pr =>
    obtain ⟨p, r⟩ := pr
    let T := setTwo U a b r p
    have hread' : Works (splitFrame a b t) ((S a).length + 2) U (some ((), T)) := by
      simpa [he, T] using hread
    have hp := (undelimit_lengths he).1
    have hb' : T b = p := by simp [T, setTwo]
    cases hc : S c with
    | nil =>
      have hf : Works (indexFinish b (S c).head?) 1 T (some (false, T)) := by
        simpa [indexFinish, hc] using pure_run false T
      have h := bind_some (q := cont) hpop
        (bind_some (q := fun _ : Unit => indexFinish b (S c).head?) hread' hf)
      simpa [hc, T, U] using h.mono (by omega : 1 + ((S a).length + 2) + 1 ≤ _)
    | cons bit tail =>
      have hclear := clear_run b T
      rw [hb'] at hclear
      have hf : Works (indexFinish b (S c).head?) (p.length + 1 + 1) T
          (some (true, update T b [])) := by
        simpa [indexFinish, hc] using
          bind_some (q := fun _ : Unit => pure true) hclear (pure_run true (update T b []))
      have h := bind_some (q := cont) hpop
        (bind_some (q := fun _ : Unit => indexFinish b (S c).head?) hread' hf)
      have hbound : 1 + ((S a).length + 2 + (p.length + 1 + 1)) ≤ 2 * (S a).length + 7 := by
        omega
      simpa [hc, T, U] using h.mono hbound

private theorem finalTables_eq (a b c : K) {S T : Store K}
    (h : ∀ k, k ≠ a → k ≠ b → k ≠ c → T k = S k) (p r : List Bool) :
    setTwo (update T c []) a b r p = setTwo (update S c []) a b r p := by
  funext k
  by_cases ha : k = a <;> by_cases hb : k = b <;> by_cases hc : k = c <;>
    simp_all [setTwo]

private theorem indexFrame_run_aux (a b c t : K) (hd : Distinct4 a b c t)
    (n L : ℕ) (S : Store K) (hn : (S c).length = n) (hL : (S a).length ≤ L)
    (hb : S b = []) (ht : S t = []) :
    Works (indexFrame a b c t) ((n + 1) * (2 * L + 7)) S
      ((indexedFrame n (S a)).map fun (p, r) => ((), setTwo (update S c []) a b r p)) := by
  induction n generalizing S with
  | zero =>
    have he : S c = [] := List.length_eq_zero_iff.mp hn
    have hs := indexStep_run a b c t hd S hb ht
    cases hp : undelimit (S a) with
    | none =>
      have hr := repeat_fail (by simpa [hp] using hs)
      simpa [indexFrame, indexedFrame, hp] using hr.mono (by omega : 2 * (S a).length + 7 ≤ _)
    | some pr =>
      obtain ⟨p, r⟩ := pr
      have hstep : Works (indexStep a b c t) (2 * (S a).length + 7) S
          (some (false, setTwo (update S c []) a b r p)) := by
        simpa [he, hp] using hs
      have hr := repeat_stop hstep
      simpa [indexFrame, indexedFrame, hp] using hr.mono (by omega : 2 * (S a).length + 7 ≤ _)
  | succ n ih =>
    have hs := indexStep_run a b c t hd S hb ht
    cases hp : undelimit (S a) with
    | none =>
      have hr := repeat_fail (by simpa [hp] using hs)
      have hlim : 2 * (S a).length + 7 ≤ (n + 1 + 1) * (2 * L + 7) :=
        (by omega : 2 * (S a).length + 7 ≤ 2 * L + 7).trans
          (by simp : 2 * L + 7 ≤ (n + 1 + 1) * (2 * L + 7))
      simpa [indexFrame, indexedFrame, hp] using hr.mono hlim
    | some pr =>
      obtain ⟨p, r⟩ := pr
      cases he : S c with
      | nil => simp [he] at hn
      | cons bit tail =>
        let T := update (setTwo (update S c tail) a b r p) b []
        have hstep : Works (indexStep a b c t) (2 * (S a).length + 7) S (some (true, T)) := by
          simpa [he, hp, T] using hs
        have hTa : T a = r := by simp [T, setTwo, hd.ab]
        have hTb : T b = [] := by simp [T]
        have hTc : T c = tail := by simp [T, setTwo, hd.ata.symm, hd.bta.symm]
        have hTt : T t = [] := by simp [T, setTwo, hd.atb.symm, hd.btb.symm, hd.tatb.symm, ht]
        have hn' : (T c).length = n := by simpa [he, hTc] using hn
        have hrec := ih T hn' (by rw [hTa]; exact (undelimit_lengths hp).2.trans hL) hTb hTt
        rw [hTa] at hrec
        have hstate (p' r' : List Bool) :
            setTwo (update T c []) a b r' p' = setTwo (update S c []) a b r' p' := by
          apply finalTables_eq
          intro k ka kb kc
          simp [T, setTwo, ka, kb, kc]
        simp_rw [hstate] at hrec
        have hstep' := hstep.mono (by omega : 2 * (S a).length + 7 ≤ 2 * L + 7)
        have hfin := repeat_more hstep' hrec
        have hB : (2 * L + 7) + (n + 1) * (2 * L + 7) = (n + 1 + 1) * (2 * L + 7) := by
          simp only [Nat.add_mul, Nat.one_mul]
          omega
        rw [hB] at hfin
        simpa [indexFrame, indexedFrame, hp] using hfin

/-- **Bounded frame lookup on arbitrary raw words.**
The lookup works on every input word with a step bound determined by the raw word
and the physical index length. If any traversed frame is invalid the result is failure.

Source: derived here. -/
theorem indexFrame_run (a b c t : K) (hd : Distinct4 a b c t) (S : Store K)
    (hb : S b = []) (ht : S t = []) :
    Works (indexFrame a b c t) (((S c).length + 1) * (2 * (S a).length + 7)) S
      ((indexedFrame (S c).length (S a)).map
        fun (p, r) => ((), setTwo (update S c []) a b r p)) :=
  indexFrame_run_aux a b c t hd _ _ S rfl le_rfl hb ht

end Cslib.Complexity.PolynomialEncoding.StackWords
