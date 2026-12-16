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
# Composing a verified transformation with a framed input scan

A caller supplies a machine routine that changes one payload stack, with its actual run
contract. Iterate that routine over a delimiter-framed list. The result accumulates in reverse
order, so a single final reversal suffices. The proof keeps separate bounds for the encoded
input, the caller's step time and each fragment's generated size.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function MetaMathlibExt.BitstringEncoding
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/- One loop iteration: read a frame, call the payload routine, and move its result to the
reverse accumulator. Slots 0, 1, 2, and 3 are the input, payload, scratch, and accumulator. -/
noncomputable def mapFrameStep (l : Fin 4 ↪ K) (body : Program K Unit) : Program K Bool :=
  bind (empty (l 0)) fun done =>
    if done then pure false else
      bind (splitFrame (l 0) (l 1) (l 2)) fun _ =>
        bind body fun _ => bind (move (l 1) (l 3)) (fun _ => pure true)

/-- **Map the payloads of a framed stack word.**
Scan all frames and accumulate the successive output fragments in reverse.

Source: introduced here. -/
noncomputable def mapFrames (l : Fin 4 ↪ K) (body : Program K Unit) : Program K Unit :=
  iterate (mapFrameStep l body)

/-- **Bounded framed-word mapping implements the payload map.**
A proof over actual TM2 runs: a scan does one call per row, plus one final empty check.
The postcondition names the exact reverse concatenation of all generated fragments.

Source: derived here. -/
theorem mapFrames_run (l : Fin 4 ↪ K) (body : Program K Unit) (g : List Bool → List Bool)
    (safe : Store K → Prop)
    (hsafe : ∀ S T, (∀ k, k ∉ Set.range l → T k = S k) → safe S → safe T)
    (B N M : ℕ) (rows : List (List Bool))
    (hbody : ∀ w ∈ rows, ∀ S, safe S → S (l 1) = w →
      Works body B S (some ((), update S (l 1) (g w))))
    (hsize : ∀ w ∈ rows, (g w).length ≤ M) (S : Store K)
    (hS : safe S) (hx : S (l 0) = rows.flatMap delimit) (hh : (S (l 0)).length ≤ N)
    (hp : S (l 1) = []) (ht : S (l 2) = []) :
    ∃ T, Works (mapFrames l body) ((rows.length + 1) * (N + B + M + 6)) S (some ((), T)) ∧
      T (l 0) = [] ∧ T (l 1) = [] ∧ T (l 2) = [] ∧
      T (l 3) = (rows.flatMap g).reverse ++ S (l 3) ∧
      (∀ k, k ∉ Set.range l → T k = S k) := by
  let b := N + B + M + 6
  have hn {i j : Fin 4} (h : i ≠ j) : l i ≠ l j := fun he => h (l.injective he)
  have hn' {i : Fin 4} {k : K} (h : k ∉ Set.range l) : k ≠ l i :=
    fun e => h ⟨i, e.symm⟩
  induction rows generalizing S with
  | nil =>
    have he : Works (empty (l 0)) 1 S (some (true, S)) := by
      simpa [hx] using empty_run (l 0) S
    have h : Works (mapFrameStep l body) (1 + 1) S (some (false, S)) :=
      bind_some he (pure_run false S)
    refine ⟨S, (repeat_stop h).mono (by simp), ?_, hp, ht, by simp, fun _ _ => rfl⟩
    simpa using hx
  | cons w ws ih =>
    have hx' : S (l 0) = delimit w ++ ws.flatMap delimit := hx
    have hne : (S (l 0)).isEmpty = false := by
      rw [hx']
      have he : 0 < (delimit w).length := by rw [length_delimit]; omega
      cases hf : delimit w <;> simp_all
    have hread : undelimit (S (l 0)) = some (w, ws.flatMap delimit) :=
      (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mpr hx'
    let T := setTwo S (l 0) (l 1) (ws.flatMap delimit) w
    let U := update T (l 1) (g w)
    let V := setTwo U (l 1) (l 3) [] ((g w).reverse ++ S (l 3))
    have hT : T (l 1) = w := by simp [T, setTwo]
    have hTo : ∀ k, k ∉ Set.range l → T k = S k := by
      intro k hk
      simp only [T, setTwo, update_of_ne (hn' hk)]
    have hTu : U (l 1) = g w := update_self _ _ _
    have hUa : U (l 3) = S (l 3) := by
      simp [T, U, setTwo, hn (show (3 : Fin 4) ≠ 0 by decide),
        hn (show (3 : Fin 4) ≠ 1 by decide)]
    have hVo : ∀ k, k ∉ Set.range l → V k = S k := by
      intro k hk
      simpa only [V, U, setTwo, update_of_ne (hn' hk)] using hTo k hk
    have hV0 : V (l 0) = ws.flatMap delimit := by
      simp [V, U, T, setTwo, hn (show (0 : Fin 4) ≠ 1 by decide),
        hn (show (0 : Fin 4) ≠ 3 by decide)]
    have hV1 : V (l 1) = [] := by simp [V, setTwo, hn (show (1 : Fin 4) ≠ 3 by decide)]
    have hV2 : V (l 2) = [] := by
      simp [V, U, T, setTwo, ht, hn (show (2 : Fin 4) ≠ 0 by decide),
        hn (show (2 : Fin 4) ≠ 1 by decide), hn (show (2 : Fin 4) ≠ 3 by decide)]
    have hV3 : V (l 3) = (g w).reverse ++ S (l 3) := by simp [V, setTwo]
    have hVlen : (V (l 0)).length ≤ N := by
      rw [hV0]
      rw [hx', List.length_append] at hh
      omega
    have hE : Works (empty (l 0)) 1 S (some (false, S)) := by
      simpa only [hne] using empty_run (l 0) S
    have hSplit := splitFrame_run (l 0) (l 1) (l 2)
      (hn (by decide)) (hn (by decide)) (hn (by decide)) S ht
    have hSplit' : Works (splitFrame (l 0) (l 1) (l 2)) ((S (l 0)).length + 2) S
        (some ((), T)) := by simpa [hread, hp, T] using hSplit
    have hCall := hbody w (by simp) T (hsafe S T hTo hS) hT
    have hMove : Works (move (l 1) (l 3)) ((g w).length + 1) U (some ((), V)) := by
      simpa only [hTu, hUa] using move_run (l 1) (l 3) (hn (by decide)) U
    have hstep : Works (mapFrameStep l body) b S (some (true, V)) := by
      unfold mapFrameStep
      refine (bind_some hE (bind_some hSplit' (bind_some hCall
        (bind_some hMove (pure_run true V))))).mono ?_
      have hM := hsize w (by simp)
      dsimp only [b]
      omega
    obtain ⟨W, hloop, hW0, hW1, hW2, hW3, hWo⟩ :=
      ih (fun u hu => hbody u (by simp [hu])) (fun u hu => hsize u (by simp [hu])) V
        (hsafe S V hVo hS) hV0 hVlen hV1 hV2
    refine ⟨W, (repeat_more hstep hloop).mono ?_, hW0, hW1, hW2, ?_, ?_⟩
    · change b + (ws.length + 1) * b ≤ ((w :: ws).length + 1) * b
      apply le_of_eq
      calc
        b + (ws.length + 1) * b = (1 + (ws.length + 1)) * b := by
          simpa only [one_mul] using (Nat.add_mul 1 (ws.length + 1) b).symm
        _ = ((w :: ws).length + 1) * b := by
          have he : 1 + (ws.length + 1) = (w :: ws).length + 1 := by
            simp only [List.length_cons]
            omega
          rw [he]
    · simp only [List.flatMap_cons, List.reverse_append, hW3, hV3, List.append_assoc]
    · intro k hk
      exact (hWo k hk).trans (hVo k hk)

end Cslib.Complexity.PolynomialEncoding.StackWords
