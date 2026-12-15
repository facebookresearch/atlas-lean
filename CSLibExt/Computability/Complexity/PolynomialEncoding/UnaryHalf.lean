/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnarySubtract

/-!
# Halving an even unary count

Consume two marks at each iteration while adding one to the destination. The source is
empty at exit and the cost of the computation is linear in the original count.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function MetaMathlibExt.TM2Program
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- The arithmetic pass is used only for an even source word.
noncomputable def halfUnaryStep (src dst : K) : Program K Bool :=
  bind (empty src) fun done => if done then pure false else
    bind (decrementUnary src) fun _ => bind (decrementUnary src) fun _ =>
      bind (pushWord dst [true]) (fun _ => pure true)

-- Consume the even count, accumulating its half.
noncomputable def halfUnary (src dst : K) : Program K Unit := iterate (halfUnaryStep src dst)

-- Exact result and full frame for the even count pass.
theorem halfUnary_run (src dst : K) (hne : src ≠ dst) (S : Store K) (n b : ℕ)
    (hs : S src = cnt true (2 * n)) (hb : S dst = cnt true b) :
    Works (halfUnary src dst) (7 * n + 2) S
      (some ((), setTwo S src dst [] (cnt true (b + n)))) := by
  let next (done : Bool) : Program K Bool := if done then pure false else
    bind (decrementUnary src) fun _ => bind (decrementUnary src) fun _ =>
      bind (pushWord dst [true]) (fun _ => pure true)
  induction n generalizing S b with
  | zero =>
    have hs' : S src = [] := hs
    have hEmpty : Works (empty src) 1 S (some (true, S)) := by
      simpa only [hs', List.isEmpty_nil] using empty_run src S
    have hStep : Works (halfUnaryStep src dst) 2 S (some (false, S)) :=
      bind_some (q := next) hEmpty (pure_run false S)
    rw [setTwo, ← hs', update_eq_self]
    change Works (halfUnary src dst) 2 S (some ((), update S dst (cnt true b)))
    rw [← hb, update_eq_self]
    exact repeat_stop hStep
  | succ n ih =>
    let A := update S src (cnt true (2 * n + 1))
    let B := update S src (cnt true (2 * n))
    let T := setTwo S src dst (cnt true (2 * n)) (cnt true (b + 1))
    have hs' : S src = cnt true ((2 * n + 1) + 1) := by
      have h : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
      rwa [← h]
    have hEmpty : Works (empty src) 1 S (some (false, S)) := by
      simpa only [hs', cnt, List.replicate_succ, List.isEmpty_cons] using empty_run src S
    have hA := decrementUnary_run src S (2 * n + 1 + 1) hs'
    rw [Nat.add_sub_cancel] at hA
    have hB := decrementUnary_run src A (2 * n + 1) (update_self _ _ _)
    simp only [A, update_idem, Nat.add_sub_cancel] at hB
    have hb' : B dst = cnt true b := (update_of_ne hne.symm _ _).trans hb
    have hPush := pushWord_run dst [true] B
    rw [hb'] at hPush
    have hDone : Works (pushWord dst [true]) 1 B (some ((), T)) := hPush
    have hNext : Works (next false) 6 S (some (true, T)) :=
      bind_some (q := fun _ => bind (decrementUnary src) fun _ =>
        bind (pushWord dst [true]) (fun _ => pure true)) hA
          (bind_some (q := fun _ => bind (pushWord dst [true]) (fun _ => pure true)) hB
            (bind_some (q := fun _ => pure true) hDone (pure_run true T)))
    have hStep : Works (halfUnaryStep src dst) 7 S (some (true, T)) :=
      bind_some (q := next) hEmpty hNext
    have ht_src : T src = cnt true (2 * n) := by simp [T, setTwo, hne]
    have ht_dst : T dst = cnt true (b + 1) := update_self _ _ _
    have hTail := ih T (b + 1) ht_src ht_dst
    have hFinal : setTwo T src dst [] (cnt true (b + 1 + n)) =
        setTwo S src dst [] (cnt true (b + (n + 1))) := by
      have he : b + 1 + n = b + (n + 1) := by omega
      rw [he]
      funext k
      by_cases hsrc : k = src
      · subst k; simp [setTwo, hne]
      by_cases hdst : k = dst
      · subst k; simp [setTwo]
      simp [T, setTwo, hsrc, hdst]
    rw [hFinal] at hTail
    exact (repeat_more hStep hTail).mono (by omega)

end Cslib.Complexity.PolynomialEncoding.StackWords
