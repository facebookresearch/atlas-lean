/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.FramedCNF.Block
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackWords
import CSLibExt.Computability.CookLevin

/-!
# Reading and comparing framed words in a stack program

When reading a frame, consume just the first payload and leave the rest. When comparing two
whole words, first transfer their common prefix to scratch, then restore both inputs. These
contracts avoid decoding a variable label to a unary length merely to compare it.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open StackProgram.Code.Partial

/- **The payload of a member frame fits in the full framed word.**
If `w` is one of the payloads in `rows`, its length is at most the length of the
concatenation of the delimited rows.

Source: derived here. -/
theorem framed_len_bound (rows : List (List Bool)) {w : List Bool} (hw : w ∈ rows) :
    w.length ≤ (rows.flatMap delimit).length := by
  induction rows with
  | nil => exact (List.not_mem_nil hw).elim
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp hw with rfl | ht
    · omega
    · have hh := ih ht
      omega

variable {K : Type} [DecidableEq K]

/-- **Read the first framed stack word.**
Read the first delimiter frame from `a` and prepend its payload to `b`.

Source: introduced here. -/
def splitFrame (a b tmp : K) : Program K Unit where
  Lab := Bool
  start := false
  prog pc ret
    | false => FramedCNF.Block.read a tmp some id (pc false) (pc true) (ret none)
    | true => moveB tmp b some id (pc true) (ret (some ()))

/-- **The stack frame reader implements canonical decoding.**
The split implements the canonical frame decoder, including the failure exit.

Source: derived here. -/
theorem splitFrame_run (a b tmp : K) (hab : a ≠ b) (hat : a ≠ tmp) (hbt : b ≠ tmp)
    (S : Store K) (ht : S tmp = []) :
    Works (splitFrame a b tmp) ((S a).length + 2) S
      ((undelimit (S a)).map (fun (p, r) => ((), setTwo S a b r (p ++ S b)))) := by
  intro L M pc ret hm v
  cases hu : undelimit (S a) with
  | none =>
    obtain ⟨w, T, hr⟩ := FramedCNF.Block.run_none (a := a) (b := tmp) (d := some) (g := id)
      (self := pc false) (good := pc true) (bad := ret none) (hm false) hat id (fun _ => rfl)
      (S a) v S (by simp) hu
    exact ⟨none, T, w, hr.mono (by omega), rfl⟩
  | some pr =>
    obtain ⟨p, r⟩ := pr
    have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
    obtain ⟨T, h₁, hTa, hTt, hT⟩ := FramedCNF.Block.run_delimit
      (a := a) (b := tmp) (d := some) (g := id) (self := pc false) (good := pc true)
      (bad := ret none) (hm false) hat id (fun _ => rfl) p r v S (by simpa using he)
    have htr : T tmp = p.reverse := by simpa [ht] using hTt
    obtain ⟨w, U, h₂, hUt, hUb, hU⟩ := moveB_run (a := tmp) (b := b) (d := some) (g := id)
      (self := pc true) (next := ret (some ())) (hm true) hbt.symm p.reverse p.reverse [] false T
      (by simpa using htr) (by simp [IsBitBlock]) rfl
    refine ⟨some (), U, w, (h₁.trans h₂).le ?_, ?_⟩
    · rw [he]
      simp [length_delimit]
      omega
    · apply congrArg (fun X : Store K => some ((), X))
      funext k
      by_cases hk : k = b
      · subst k
        simpa [setTwo, hT _ hab.symm hbt] using hUb
      rw [setTwo, update_of_ne hk]
      by_cases hka : k = a
      · subst k
        rw [hU _ hat hab, hTa, update_self]
      rw [update_of_ne hka]
      by_cases hkt : k = tmp
      · subst k
        exact hUt.trans ht.symm
      · exact (hU k hkt hk).trans (hT k hka hkt)

/-- **Compare two stack words without consuming them.**
Compare two whole words, restoring the input words and both scratch stacks before exit.

Source: introduced here. -/
def equalWord (a b ta tb : K) : Program K Bool where
  Lab := Option (Bool × Bool)
  start := none
  prog pc ret
    | none => cmpB a b ta tb some some id id (pc none)
        (pc (some (true, false))) (pc (some (false, false)))
    | some (eq, false) => moveB ta a some id (pc (some (eq, false))) (pc (some (eq, true)))
    | some (eq, true) => moveB tb b some id (pc (some (eq, true))) (ret (some eq))

/-- **The stack word comparison is correct and bounded.**
The comparison result agrees with equality of the complete words. Its cost is bounded by
three times the first word's length plus three, even on distinct or noncanonical words.

Source: derived here. -/
theorem equalWord_run (a b ta tb : K) (hd : Distinct4 a b ta tb) (S : Store K)
    (hta : S ta = []) (htb : S tb = []) :
    Works (equalWord a b ta tb) (3 * (S a).length + 3) S (some (decide (S a = S b), S)) := by
  intro L M pc ret hm v
  let answer := decide (S a = S b)
  obtain ⟨p, w, T, hpa, hpb, -, hcmp, hTa, hTb, hTta, hTtb, hT⟩ :=
    cmpB_run (a := a) (b := b) (ta := ta) (tb := tb) (da := some) (db := some)
      (ea := id) (eb := id) (self := pc none) (eqL := pc (some (true, false)))
      (neL := pc (some (false, false))) (hm none) hd
      (S a) (S b) (S a) [] (S b) [] v S (by simp) (by simp)
      (by simp [IsBitBlock]) (by simp [IsBitBlock]) rfl rfl
  have hlabel : (if S a = S b then pc (some (true, false)) else pc (some (false, false))) =
      pc (some (answer, false)) := by
    by_cases h : S a = S b <;> simp [answer, h]
  rw [hlabel] at hcmp
  obtain ⟨w', U, h₁, hUta, hUa, hU⟩ := moveB_restore (a := a) (da := some)
    (t := ta) (dt := some) (et := id) (ga := id)
    (self' := pc (some (answer, false))) (next := pc (some (answer, true)))
    (hm (some (answer, false))) hd.ata.symm (fun _ => rfl) (fun _ _ h => (Option.some.inj h).symm)
    (S a) p (S a) [] [] w T (by simp [IsBitBlock]) hpa (by simpa [hta] using hTta) hTa rfl
  obtain ⟨w'', V, h₂, hVtb, hVb, hV⟩ := moveB_restore (a := b) (da := some)
    (t := tb) (dt := some) (et := id) (ga := id)
    (self' := pc (some (answer, true))) (next := ret (some answer))
    (hm (some (answer, true))) hd.btb.symm (fun _ => rfl) (fun _ _ h => (Option.some.inj h).symm)
    (S b) p (S b) [] [] w' U (by simp [IsBitBlock]) hpb
    (by simpa [hU _ hd.tatb.symm hd.atb.symm, htb] using hTtb)
    (by rwa [hU _ hd.bta hd.ab.symm]) rfl
  have he : V = S := by
    funext k
    by_cases hkb : k = b
    · subst k
      simpa using hVb
    by_cases hktb : k = tb
    · subst k
      exact hVtb.trans htb.symm
    rw [hV k hktb hkb]
    by_cases hka : k = a
    · subst k
      simpa using hUa
    by_cases hkta : k = ta
    · subst k
      exact hUta.trans hta.symm
    rw [hU k hkta hka, hT k hka hkb hkta hktb]
  subst V
  refine ⟨some answer, S, w'', ((hcmp.trans h₁).trans h₂).le ?_, rfl⟩
  have hp := hpa.length_le
  omega

end Cslib.Complexity.PolynomialEncoding.StackWords
