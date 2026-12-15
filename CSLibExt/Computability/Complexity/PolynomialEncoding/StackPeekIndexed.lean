/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrameIndex
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.CookLevin

/-!
# Read a framed table without consuming the table or index

Copy the two input words into disposable stacks, look up a framed element,
and clear the rest of the copied table. The physical index length controls
the number of frames skipped, even when table payloads encode large naturals.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Read a table entry by its physical index.** Stacks 0 and 1 are the table and unary index;
stack 2 receives the payload and stacks 3–5 are temporary.

Source: derived here. -/
noncomputable def peekIndexedFrame (k : Fin 6 ↪ K) : Program K Unit :=
  bind (copy (k 0) (k 3) (k 5)) fun _ =>
    bind (copy (k 1) (k 4) (k 5)) fun _ =>
      bind (indexFrame (k 3) (k 2) (k 4) (k 5)) fun _ => clear (k 3)

private theorem indexedFrame_suffix {n : ℕ} {raw p r : List Bool}
    (h : indexedFrame n raw = some (p, r)) : r.length ≤ raw.length := by
  induction n generalizing raw with
  | zero =>
    change undelimit raw = some (p, r) at h
    rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h, List.length_append]
    omega
  | succ n ih =>
    cases h₀ : undelimit raw with
    | none => simp only [indexedFrame, h₀, Option.bind, reduceCtorEq] at h
    | some pr =>
      obtain ⟨part, rest⟩ := pr
      have h₁ : indexedFrame n rest = some (p, r) := by
        simpa only [indexedFrame, h₀, Option.bind] using h
      have hh : rest.length ≤ raw.length := by
        rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h₀, List.length_append]
        omega
      exact (ih h₁).trans hh

/-- **Table lookup preserves the original table and index.** The actual time bound charges the
copies, framed access, and removal of the scratch suffix. Bad traversed frames cause failure.

Source: derived here. -/
theorem peekIndexedFrame_run (k : Fin 6 ↪ K) (S : Store K)
    (h2 : S (k 2) = []) (h3 : S (k 3) = []) (h4 : S (k 4) = []) (h5 : S (k 5) = []) :
    Works (peekIndexedFrame k)
      (3 * (S (k 0)).length + 2 * (S (k 1)).length + 5 +
        ((S (k 1)).length + 1) * (2 * (S (k 0)).length + 7)) S
      ((indexedFrame (S (k 1)).length (S (k 0))).map fun (p, _) => ((), update S (k 2) p)) := by
  let a := k 0
  let b := k 1
  let dst := k 2
  let s := k 3
  let c := k 4
  let t := k 5
  let P := copy a s t
  let Q := copy b c t
  let R := indexFrame s dst c t
  let A := update S s (S a)
  let B := update A c (S b)
  have ha {i : Fin 6} (hi : i ≠ 3) : A (k i) = S (k i) :=
    update_of_ne (k.injective.ne hi) _ _
  have hb {i : Fin 6} (hi : i ≠ 4) : B (k i) = A (k i) :=
    update_of_ne (k.injective.ne hi) _ _
  have hAs : A s = S a := update_self _ _ _
  have hAb : A b = S b := ha (by decide)
  have hAc : A c = [] := (ha (by decide)).trans h4
  have hAt : A t = [] := (ha (by decide)).trans h5
  have hBs : B s = S a := (hb (by decide)).trans hAs
  have hBc : B c = S b := update_self _ _ _
  have hBd : B dst = [] := (hb (by decide)).trans ((ha (by decide)).trans h2)
  have hBt : B t = [] := (hb (by decide)).trans hAt
  have hP : Works P (2 * (S a).length + 2) S (some ((), A)) := by
    have h := copy_run a s t (k.injective.ne (by decide)) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) S h5
    simpa only [show S s = [] from h3, List.append_nil] using h
  have hQ : Works Q (2 * (S b).length + 2) A (some ((), B)) := by
    have h := copy_run b c t (k.injective.ne (by decide)) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) A hAt
    simpa only [hAb, hAc, List.append_nil] using h
  have hd : Distinct4 s dst c t :=
    ⟨k.injective.ne (by decide), k.injective.ne (by decide), k.injective.ne (by decide),
      k.injective.ne (by decide), k.injective.ne (by decide), k.injective.ne (by decide)⟩
  let T := ((S b).length + 1) * (2 * (S a).length + 7)
  let look := indexedFrame (S b).length (S a)
  have hR := indexFrame_run s dst c t hd B hBd hBt
  rw [hBc, hBs] at hR
  change Works (bind P (fun _ => bind Q (fun _ => bind R (fun _ => clear s))))
    (3 * (S a).length + 2 * (S b).length + 5 + T) S
    (look.map fun (p, _) => ((), update S dst p))
  cases hLook : look with
  | none =>
    have hR' : Works R T B none := by
      simpa only [show indexedFrame (S b).length (S a) = look from rfl, hLook,
        Option.map_none] using hR
    have h := bind_some (q := fun _ : Unit => bind Q (fun _ => bind R (fun _ => clear s))) hP
      (bind_some (q := fun _ : Unit => bind R (fun _ => clear s)) hQ
        (bind_none (q := fun _ : Unit => clear s) hR'))
    have hBnd : 2 * (S a).length + 2 + (2 * (S b).length + 2 + T) ≤
        3 * (S a).length + 2 * (S b).length + 5 + T := by omega
    exact h.mono hBnd
  | some pr =>
    obtain ⟨p, r⟩ := pr
    let U := setTwo (update B c []) s dst r p
    have hR' : Works R T B (some ((), U)) := by
      simpa only [show indexedFrame (S b).length (S a) = look from rfl, hLook,
        Option.map_some] using hR
    have hs' : s ≠ dst := k.injective.ne (by decide)
    have hUs : U s = r := by simp only [U, setTwo, update_of_ne hs', update_self]
    have he : update U s [] = update S dst p := by
      have hsd : s ≠ dst := hs'
      have hsc : s ≠ c := k.injective.ne (by decide)
      have hcd : c ≠ dst := k.injective.ne (by decide)
      funext j
      by_cases hjd : j = dst
      · subst j
        simp [U, B, A, setTwo, hsd.symm]
      by_cases hjs : j = s
      · subst j
        simp [U, B, A, setTwo, hsd, show S s = [] from h3]
      by_cases hjc : j = c
      · subst j
        simp [U, B, A, setTwo, hsc.symm, hcd, show S c = [] from h4]
      simp [U, B, A, setTwo, hjd, hjs, hjc]
    have hC := clear_run s U
    rw [hUs, he] at hC
    have h := bind_some (q := fun _ : Unit => bind Q (fun _ => bind R (fun _ => clear s))) hP
      (bind_some (q := fun _ : Unit => bind R (fun _ => clear s)) hQ
        (bind_some (q := fun _ : Unit => clear s) hR' hC))
    have hrLen : r.length ≤ (S a).length := indexedFrame_suffix hLook
    have hBnd : 2 * (S a).length + 2 + (2 * (S b).length + 2 + (T + (r.length + 1))) ≤
        3 * (S a).length + 2 * (S b).length + 5 + T := by omega
    exact h.mono hBnd

/-- **Reading a framed table agrees with indexing its payload list.**

Source: derived here. -/
theorem indexedFrame_getElem? (words : List (List Bool)) (n : ℕ) :
    (indexedFrame n (words.map delimit).flatten).map Prod.fst = words[n]? := by
  induction words generalizing n with
  | nil => cases n <;> rfl
  | cons p ps ih =>
    cases n with
    | zero =>
      change (undelimit (delimit p ++ (ps.map delimit).flatten)).map Prod.fst = _
      rw [undelimit_delimit]
      rfl
    | succ n =>
      change ((undelimit (delimit p ++ (ps.map delimit).flatten)).bind
        (fun w => indexedFrame n w.2)).map Prod.fst = _
      rw [undelimit_delimit]
      exact ih n

/-- **Decode the selected field exactly as in the canonical natural list codec.** Noncanonical
payloads use the same total natural decoder; an index beyond the list produces `none`.

Source: derived here. -/
theorem indexedFrame_decodeNat_getElem? (raw : List Bool) (as : List ℕ)
    (h : bitDecode (α := List ℕ) raw = some as) (n : ℕ) :
    (indexedFrame n raw).map (fun w => Computability.decodeNat w.1) = as[n]? := by
  rw [decode_list_nat] at h
  obtain ⟨words, hw, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hw, List.getElem?_map, ← indexedFrame_getElem? words n, Option.map_map]
  rfl

end Cslib.Complexity.PolynomialEncoding.StackWords
