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
# Reading a fixed list of fields from a framed word

Each generated object carries a fixed number of fields. Split those fields on distinct empty
registers, while leaving the following objects unread. The actual bound charges scanning the
input suffix once per requested field, not just the length of the retained fields.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function MetaMathlibExt.BitstringEncoding
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- Read one frame into each destination, in the given order. -/
noncomputable def readFrameFields (src tmp : K) : List K → Program K Unit
  | [] => pure ()
  | d :: ds => bind (splitFrame src d tmp) (fun _ => readFrameFields src tmp ds)

/-- Install a corresponding sequence of words into their fields. -/
def putFrameFields (S : Store K) : List K → List (List Bool) → Store K
  | [], _ => S
  | _, [] => S
  | d :: ds, w :: ws => putFrameFields (update S d w) ds ws

/-- A fixed number of canonical frames is consumed and the original suffix remains unread.
The scratch, all other fields, and external stacks are unchanged. -/
theorem readFrameFields_run (src tmp : K) (rs : List K) (S : Store K)
    (words tail : List (List Bool)) (N : ℕ) (hnt : src ≠ tmp) (hs : src ∉ rs) (ht : tmp ∉ rs)
    (hr : rs.Nodup) (hcount : rs.length = words.length)
    (h₀ : S src = (words ++ tail).flatMap delimit) (hN : (S src).length ≤ N)
    (he : ∀ k ∈ rs, S k = []) (h₂ : S tmp = []) :
    Works (readFrameFields src tmp rs) (rs.length * (N + 2) + 1) S
      (some ((), putFrameFields (update S src (tail.flatMap delimit)) rs words)) := by
  induction rs generalizing S words with
  | nil =>
    have hw : words = [] := List.length_eq_zero_iff.mp hcount.symm
    subst words
    have h : update S src (tail.flatMap delimit) = S := by
      change S src = tail.flatMap delimit at h₀
      rw [← h₀, update_eq_self]
    simpa only [readFrameFields, putFrameFields, h, List.length_nil, Nat.zero_mul, Nat.zero_add]
      using pure_run () S
  | cons d ds ih =>
    cases words with
    | nil => simp at hcount
    | cons w ws =>
      let rem := (ws ++ tail).flatMap delimit
      let T := setTwo S src d rem w
      have hsd : src ≠ d := fun e => hs (List.mem_cons.mpr (Or.inl e))
      have hs' : src ∉ ds := fun h => hs (List.mem_cons_of_mem _ h)
      have htd : tmp ≠ d := fun e => ht (List.mem_cons.mpr (Or.inl e))
      have ht' : tmp ∉ ds := fun h => ht (List.mem_cons_of_mem _ h)
      obtain ⟨hdd, hds⟩ := List.nodup_cons.mp hr
      have heq : S src = delimit w ++ rem := h₀
      have hRead : undelimit (S src) = some (w, rem) :=
        (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mpr heq
      have h := splitFrame_run src d tmp hsd hnt htd.symm S h₂
      have hSplit : Works (splitFrame src d tmp) ((S src).length + 2) S (some ((), T)) := by
        simpa only [hRead, Option.map_some, he d List.mem_cons_self, List.append_nil] using h
      have ht₀ : T src = rem := by simp [T, setTwo, hsd]
      have htN : (T src).length ≤ N := by
        rw [ht₀]
        rw [heq, List.length_append] at hN
        omega
      have ht₂ : T tmp = [] := by simp [T, setTwo, hnt.symm, htd, h₂]
      have htRest (k : K) (hk : k ∈ ds) : T k = [] := by
        have hk0 : k ≠ src := fun h => hs' (h ▸ hk)
        have hkd : k ≠ d := fun h => hdd (h ▸ hk)
        simp only [T, setTwo, update_of_ne hk0, update_of_ne hkd, he k (List.mem_cons_of_mem _ hk)]
      have hLen : ds.length = ws.length := Nat.succ.inj hcount
      have hTail := ih T ws hs' ht' hds hLen ht₀ htN htRest ht₂
      have hStore : update T src (tail.flatMap delimit) =
          update (update S src (tail.flatMap delimit)) d w := by
        simp only [T, setTwo]
        rw [update_comm hsd.symm, update_idem]
      rw [hStore] at hTail
      have h := bind_some (q := fun _ => readFrameFields src tmp ds) hSplit hTail
      refine h.mono ?_
      change (S src).length + 2 + (ds.length * (N + 2) + 1) ≤ (ds.length + 1) * (N + 2) + 1
      rw [Nat.succ_mul ds.length (N + 2)]
      omega

end Cslib.Complexity.PolynomialEncoding.StackWords
