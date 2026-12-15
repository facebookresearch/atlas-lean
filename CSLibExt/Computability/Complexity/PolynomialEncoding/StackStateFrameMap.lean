/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrameMap
import CSLibExt.Computability.CookLevin

/-!
# Bounded framed traversal with one evolving side register

The existing `mapFrames` code calls a subroutine on each canonical payload. If that subroutine
also updates one declared nonlocal stack, the resulting loop implements a stateful traversal.
The loop proof tracks the exact output along with the encoded state, without forcing the
mathematical state to be part of the finite control.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function MetaMathlibExt.BitstringEncoding
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K] {A : Type}

/- The output fragments of a traversal while its mathematical state evolves. -/
def statefulFrameWord (output : A → List Bool → List Bool) (next : A → List Bool → A) :
    A → List (List Bool) → List Bool
  | _, [] => []
  | a, w :: ws => output a w ++ statefulFrameWord output next (next a w) ws

/-- **Verified stateful mapping of framed payloads.**
A bounded stateful traversal implemented by `mapFrames`, with all stacks outside the loop
layout and the declared state unchanged. The invariant `ok` is propagated with the suffix.

Source: derived here. -/
theorem mapFrames_state_run (l : Fin 4 ↪ K) (state : K) (hstate : state ∉ Set.range l)
    (body : Program K Unit) (data : A → List Bool) (next : A → List Bool → A)
    (output : A → List Bool → List Bool) (ok : A → List (List Bool) → Prop)
    (safe : Store K → Prop)
    (hsafe : ∀ S T, (∀ k, k ∉ Set.range l → k ≠ state → T k = S k) → safe S → safe T)
    (hnext : ∀ a w ws, ok a (w :: ws) → ok (next a w) ws) (B N M : ℕ)
    (hbody : ∀ a w ws T, ok a (w :: ws) → safe T → T (l 1) = w → T state = data a →
      Works body B T (some ((), setTwo T (l 1) state (output a w) (data (next a w)))))
    (hsize : ∀ a w ws, ok a (w :: ws) → (output a w).length ≤ M)
    (rows : List (List Bool)) (a : A) (S : Store K) (ha : ok a rows) (hS : safe S)
    (hState : S state = data a) (hx : S (l 0) = rows.flatMap delimit) (hn : (S (l 0)).length ≤ N)
    (hp : S (l 1) = []) (ht : S (l 2) = []) :
    ∃ T, Works (mapFrames l body) ((rows.length + 1) * (N + B + M + 6)) S (some ((), T)) ∧
      T (l 0) = [] ∧ T (l 1) = [] ∧ T (l 2) = [] ∧
      T (l 3) = (statefulFrameWord output next a rows).reverse ++ S (l 3) ∧
      T state = data (rows.foldl next a) ∧
      (∀ k, k ∉ Set.range l → k ≠ state → T k = S k) := by
  let C := N + B + M + 6
  have ne {i j : Fin 4} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have nes (i : Fin 4) : l i ≠ state := fun e => hstate ⟨i, e⟩
  have other {k : K} {i : Fin 4} (hk : k ∉ Set.range l) : k ≠ l i := fun e => hk ⟨i, e.symm⟩
  induction rows generalizing S a with
  | nil =>
    have hEmpty : Works (empty (l 0)) 1 S (some (true, S)) := by
      simpa [hx] using empty_run (l 0) S
    let q (done : Bool) : Program K Bool := if done then pure false else
      bind (splitFrame (l 0) (l 1) (l 2)) fun _ =>
        bind body fun _ => bind (move (l 1) (l 3)) (fun _ => pure true)
    have hDone : Works (q true) 1 S (some (false, S)) := pure_run false S
    have hw : Works (mapFrameStep l body) 2 S (some (false, S)) :=
      bind_some (q := q) hEmpty hDone
    refine ⟨S, (repeat_stop hw).mono (by simp), ?_, hp, ht, by simp [statefulFrameWord],
      hState, fun _ _ _ => rfl⟩
    exact hx
  | cons w ws ih =>
    let s := next a w
    let u := output a w
    let T := setTwo S (l 0) (l 1) (ws.flatMap delimit) w
    let U := setTwo T (l 1) state u (data s)
    let V := setTwo U (l 1) (l 3) [] (u.reverse ++ S (l 3))
    have hWord : S (l 0) = delimit w ++ ws.flatMap delimit := hx
    have hNonempty : (S (l 0)).isEmpty = false := by
      rw [hWord]
      have h : 0 < (delimit w).length := by rw [length_delimit]; omega
      cases he : delimit w <;> simp_all
    have hEmpty : Works (empty (l 0)) 1 S (some (false, S)) := by
      simpa only [hNonempty] using empty_run (l 0) S
    have hDecode : undelimit (S (l 0)) = some (w, ws.flatMap delimit) :=
      (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mpr hWord
    have hRead : Works (splitFrame (l 0) (l 1) (l 2)) ((S (l 0)).length + 2) S (some ((), T)) := by
      have h := splitFrame_run (l 0) (l 1) (l 2) (ne (by decide)) (ne (by decide))
        (ne (by decide)) S ht
      simpa only [hDecode, Option.map_some, hp, List.append_nil] using h
    have ht₁ : T (l 1) = w := update_self _ _ _
    have htState : T state = data a := by
      simp only [T, setTwo, update_of_ne (nes 0).symm, update_of_ne (nes 1).symm, hState]
    have htOutside (k : K) (hk : k ∉ Set.range l) (_ : k ≠ state) : T k = S k := by
      simp only [T, setTwo, update_of_ne (other hk)]
    have hCall := hbody a w ws T ha (hsafe S T htOutside hS) ht₁ htState
    have hu₁ : U (l 1) = u := by
      simp only [U, setTwo, update_of_ne (nes 1), update_self]
    have hu₃ : U (l 3) = S (l 3) := by
      simp only [U, T, setTwo, update_of_ne (nes 3),
        update_of_ne (ne (show (3 : Fin 4) ≠ 1 by decide)),
        update_of_ne (ne (show (3 : Fin 4) ≠ 0 by decide))]
    have hMove : Works (move (l 1) (l 3)) (u.length + 1) U (some ((), V)) := by
      simpa only [hu₁, hu₃] using move_run (l 1) (l 3) (ne (by decide)) U
    have hStep : Works (mapFrameStep l body) C S (some (true, V)) := by
      unfold mapFrameStep
      refine (bind_some hEmpty (bind_some hRead (bind_some hCall
        (bind_some hMove (pure_run true V))))).mono ?_
      have hm := hsize a w ws ha
      change u.length ≤ M at hm
      dsimp only [C]
      omega
    have hv₀ : V (l 0) = ws.flatMap delimit := by
      simp only [V, U, T, setTwo, update_of_ne (nes 0), update_self,
        update_of_ne (ne (show (0 : Fin 4) ≠ 1 by decide)),
        update_of_ne (ne (show (0 : Fin 4) ≠ 3 by decide))]
    have hv₁ : V (l 1) = [] := by
      simp only [V, setTwo, update_of_ne (ne (show (1 : Fin 4) ≠ 3 by decide)), update_self]
    have hv₂ : V (l 2) = [] := by
      simp only [V, U, T, setTwo, update_of_ne (nes 2), ht,
        update_of_ne (ne (show (2 : Fin 4) ≠ 0 by decide)),
        update_of_ne (ne (show (2 : Fin 4) ≠ 1 by decide)),
        update_of_ne (ne (show (2 : Fin 4) ≠ 3 by decide))]
    have hv₃ : V (l 3) = u.reverse ++ S (l 3) := update_self _ _ _
    have hvState : V state = data s := by
      simp only [V, U, setTwo, update_of_ne (nes 1).symm,
        update_of_ne (nes 3).symm, update_self]
    have hvOther (k : K) (hk : k ∉ Set.range l) (hne : k ≠ state) : V k = S k := by
      simp only [V, U, T, setTwo, update_of_ne (other hk), update_of_ne hne]
    have hvLen : (V (l 0)).length ≤ N := by
      rw [hv₀]
      rw [hWord, List.length_append] at hn
      omega
    obtain ⟨W, hW, hW₀, hW₁, hW₂, hW₃, hState', hf⟩ :=
      ih s V (hnext a w ws ha) (hsafe S V hvOther hS) hvState hv₀ hvLen hv₁ hv₂
    have hr := repeat_more hStep hW
    refine ⟨W, hr.mono ?_, hW₀, hW₁, hW₂, ?_, hState', ?_⟩
    · change C + (ws.length + 1) * C ≤ (ws.length + 1 + 1) * C
      rw [Nat.succ_mul (ws.length + 1) C, Nat.add_comm C]
    · simp only [statefulFrameWord, List.reverse_append, hW₃, hv₃, List.append_assoc, s, u]
    · intro k hk hne
      exact (hf k hk hne).trans (hvOther k hk hne)

end Cslib.Complexity.PolynomialEncoding.StackWords
