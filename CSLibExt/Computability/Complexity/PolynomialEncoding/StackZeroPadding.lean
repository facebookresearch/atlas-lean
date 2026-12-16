/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackWords
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackPeekIndexed
public import Mathlib.Data.List.GetD

/-!
# Supply default zero values to a validated framed table

Append one frame for the canonical natural zero per physical fuel bit.
Looking up a position below the pad length then reproduces the original
list's default-zero lookup. Raw payloads in the original table are preserved;
the caller must already have checked its framing.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function Computability MetaMathlibExt.BitstringEncoding StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Turn one physical bit into an empty-payload frame.**

Source: derived here. -/
noncomputable def zeroFramesStep (fuel out : K) : Program K Bool :=
  bind (pop fuel) fun
    | none => pure false
    | some _ => bind (pushWord out [false]) fun _ => pure true

/-- **Prepend a zero frame for each physical fuel bit.**

Source: derived here. -/
noncomputable def zeroFrames (fuel out : K) : Program K Unit := iterate (zeroFramesStep fuel out)

private theorem zeroFrames_run_aux (fuel out : K) (hd : fuel ≠ out) (S : Store K)
    (m : ℕ) (hm : (S fuel).length = m) :
    Works (zeroFrames fuel out) (3 * m + 2) S
      (some ((), setTwo S fuel out [] (List.replicate m false ++ S out))) := by
  induction m generalizing S with
  | zero =>
    have he : S fuel = [] := List.length_eq_zero_iff.mp hm
    have hS : update S fuel [] = S := by rw [← he, update_eq_self]
    have hp : Works (pop fuel) 1 S (some (none, S)) := by
      simpa only [he, List.head?_nil, List.tail_nil, hS] using pop_run fuel S
    have h := bind_some (q := fun
      | none => pure false
      | some _ => bind (pushWord out [false]) fun _ => pure true) hp (pure_run false S)
    simpa only [zeroFrames, zeroFramesStep, Nat.mul_zero, Nat.zero_add, List.replicate_zero,
      List.nil_append, setTwo, hS, update_eq_self] using repeat_stop h
  | succ m ih =>
    cases hw : S fuel with
    | nil => simp [hw] at hm
    | cons bit rest =>
      let U := update S fuel rest
      let T := setTwo S fuel out rest (false :: S out)
      have hout : U out = S out := update_of_ne hd.symm _ _
      have hp : Works (pop fuel) 1 S (some (some bit, U)) := by
        simpa only [hw, List.head?_cons, List.tail_cons] using pop_run fuel S
      have hPush : Works (pushWord out [false]) 1 U (some ((), T)) := by
        simpa only [hout, List.cons_append, List.nil_append, U, T, setTwo] using
          pushWord_run out [false] U
      let advance (head : Option Bool) : Program K Bool :=
        match head with
        | none => pure false
        | some _ => bind (pushWord out [false]) fun _ => pure true
      have hstep : Works (zeroFramesStep fuel out) 3 S (some (true, T)) := by
        change Works (bind (pop fuel) advance) (1 + (1 + 1)) S (some (true, T))
        exact bind_some (q := advance) hp
          (bind_some (q := fun _ : Unit => pure true) hPush (pure_run true T))
      have hT : T fuel = rest := by simp only [T, setTwo, update_of_ne hd, update_self]
      have hTo : T out = false :: S out := by simp only [T, setTwo, update_self]
      have hlen : (T fuel).length = m := by
        rw [hT]
        simpa only [hw, List.length_cons, Nat.add_right_cancel_iff] using hm
      have hrec := ih T hlen
      have hf : List.replicate m false ++ T out = List.replicate (m + 1) false ++ S out := by
        rw [hTo, List.replicate_add, List.append_assoc]
        rfl
      have hFin : setTwo T fuel out [] (List.replicate m false ++ T out) =
          setTwo S fuel out [] (List.replicate (m + 1) false ++ S out) := by
        rw [hf]
        funext i
        by_cases ho : i = out
        · subst i
          simp only [setTwo, update_self]
        by_cases hf' : i = fuel
        · subst i
          simp only [setTwo, update_of_ne hd, update_self]
        simp only [T, setTwo, update_of_ne ho, update_of_ne hf']
      rw [hFin] at hrec
      have h := repeat_more hstep hrec
      have hc : 3 + (3 * m + 2) = 3 * m.succ + 2 := by omega
      simpa only [zeroFrames, hc] using h

/-- **The exact linear bound for writing zero frames.**

Source: derived here. -/
theorem zeroFrames_run (fuel out : K) (hd : fuel ≠ out) (S : Store K) :
    Works (zeroFrames fuel out) (3 * (S fuel).length + 2) S
      (some ((), setTwo S fuel out [] (List.replicate (S fuel).length false ++ S out))) :=
  zeroFrames_run_aux fuel out hd S _ rfl

/-- **Copy a framed table in front of a suffix of default-zero frames.** The raw table on 0 is
unchanged, fuel on 1 is consumed, and the result starts at the top of stack 2.

Source: derived here. -/
noncomputable def padNatTable (k : Fin 4 ↪ K) : Program K Unit :=
  bind (zeroFrames (k 1) (k 2)) fun _ => copy (k 0) (k 2) (k 3)

/-- **Actual time and result of table padding.** It neither parses nor enumerates the values of
any original numeric payload. The original table's framing is checked separately.

Source: derived here. -/
theorem padNatTable_run (k : Fin 4 ↪ K) (S : Store K) (h3 : S (k 3) = []) :
    Works (padNatTable k) (3 * (S (k 1)).length + 2 * (S (k 0)).length + 4) S
      (some ((), setTwo S (k 1) (k 2) []
        (S (k 0) ++ (List.replicate (S (k 1)).length false ++ S (k 2))))) := by
  let a := k 0
  let f := k 1
  let d := k 2
  let t := k 3
  let p := List.replicate (S f).length false ++ S d
  let T := setTwo S f d [] p
  have hT {i : Fin 4} (h1 : i ≠ 1) (h2 : i ≠ 2) : T (k i) = S (k i) := by
    simp only [T, setTwo, f, d, update_of_ne (k.injective.ne h1),
      update_of_ne (k.injective.ne h2)]
  have hTa : T a = S a := hT (by decide) (by decide)
  have hTd : T d = p := update_self _ _ _
  have hTt : T t = [] := (hT (by decide) (by decide)).trans h3
  have hZ := zeroFrames_run f d (k.injective.ne (by decide)) S
  have hC := copy_run a d t (k.injective.ne (by decide)) (k.injective.ne (by decide))
    (k.injective.ne (by decide)) T hTt
  rw [hTa, hTd] at hC
  have h := bind_some (q := fun _ : Unit => copy a d t) hZ hC
  have hf : update T d (S a ++ p) = setTwo S f d [] (S a ++ p) := by
    simp only [T, setTwo, update_idem]
  rw [hf] at h
  change Works (bind (zeroFrames f d) (fun _ => copy a d t))
    (3 * (S f).length + 2 * (S a).length + 4) S _
  exact h.mono (by omega)

private theorem zero_frames_eq (m : ℕ) :
    List.replicate m false = ((List.replicate m ([] : List Bool)).map delimit).flatten := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, List.map_cons, List.flatten_cons]
    change false :: List.replicate m false = false :: _
    rw [ih]
    rfl

/-- **A padded, valid Nat table has `m` extra zero values at its end.** This preserves
noncanonical encodings of all original values.

Source: derived here. -/
theorem decode_nat_table_padding (raw : List Bool) (as : List ℕ)
    (h : bitDecode (α := List ℕ) raw = some as) (m : ℕ) :
    bitDecode (α := List ℕ) (raw ++ List.replicate m false) = some (as ++ List.replicate m 0) := by
  rw [decode_list_nat] at h
  obtain ⟨words, hw, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hw, zero_frames_eq, ← List.flatten_append, ← List.map_append,
    decode_list_nat, undelimitBlocks_flatten_delimit]
  simp only [Option.map_some, List.map_append, List.map_replicate]
  rfl

/-- **Every index below the padding bound returns the original default-zero value.**

Source: derived here. -/
theorem paddedNat_getD (raw : List Bool) (as : List ℕ)
    (h : bitDecode (α := List ℕ) raw = some as) {i m : ℕ} (hi : i < m) :
    (indexedFrame i (raw ++ List.replicate m false)).map (fun p => decodeNat p.1) =
      some (as.getD i 0) := by
  let padded := as ++ List.replicate m 0
  have hd : bitDecode (α := List ℕ) (raw ++ List.replicate m false) = some padded :=
    decode_nat_table_padding raw as h m
  rw [indexedFrame_decodeNat_getElem? _ _ hd]
  have hlen : i < padded.length := by
    simp only [padded, List.length_append, List.length_replicate]
    omega
  have hdefault : padded.getD i 0 = as.getD i 0 := by
    by_cases hs : i < as.length
    · exact List.getD_append _ _ _ _ hs
    · have hle := Nat.le_of_not_gt hs
      unfold padded
      rw [List.getD_append_right _ _ _ _ hle, List.getD_eq_default as 0 hle]
      exact List.getD_replicate 0 (by omega)
  rw [List.getElem?_eq_getElem hlen, ← List.getD_eq_getElem padded 0 hlen, hdefault]

end Cslib.Complexity.PolynomialEncoding.StackWords
