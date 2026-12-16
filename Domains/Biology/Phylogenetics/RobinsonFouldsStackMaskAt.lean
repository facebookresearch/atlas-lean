/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackMaskOffset
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackMaskOne

/-!
# Read a bit from the original RF mask on TM2

Compute the exact physical index, read the original default-aware raw entry,
and return whether it decodes to one. The whole store is restored so the
same tables can be used for more vertex, leaf and edge queries.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Place the original physical offset calculation in the leading stacks.**

Source: derived here. -/
def maskAtOffsetStacks (k : Fin 13 ↪ K) : Fin 8 ↪ K where
  toFun i := k (Fin.castLE (by decide : 8 ≤ 13) i)
  inj' := fun _ _ h => Fin.ext (congrArg (fun j : Fin 13 => j.val) (k.injective h))

/-- **Route the mask table and disposable field-reading stacks.**

Source: derived here. -/
def maskAtPeekStacks (k : Fin 13 ↪ K) : Fin 6 ↪ K :=
  (⟨![8, 5, 9, 10, 11, 12], by decide⟩ : Fin 6 ↪ Fin 13).trans k

/-- **Read the original mask bit at the supplied unary vertex indices.**

Source: derived here. -/
noncomputable def stackMaskAt (k : Fin 13 ↪ K) : Program K Bool :=
  bind (stackMaskOffset (maskAtOffsetStacks k)) fun _ =>
    bind (peekIndexedFrame (maskAtPeekStacks k)) fun _ =>
      bind (consumeMaskOne (k 9)) fun bit => bind (clear (k 5)) fun _ => pure bit

/-- **The polynomial upper bound for a single mask query.** The two parameters are the
vertex count and the raw padded mask table bit length.

Source: derived here. -/
def maskAtCost (n L : ℕ) : ℕ :=
  let cap := n * n * n
  (n * (2 * (n * n) + 6) + 4 + (n * (2 * n + 6) + 4 + (2 * n + 2))) +
    ((3 * L + 2 * cap + 5 + ((cap + 1) * (2 * L + 7))) + (L + 4 + (cap + 1 + 1)))

/-- **Actual polynomial run for the original mask query.** It uses the existing `audMask`
semantics, including noncanonical raw payloads and default values. The full initial store
is restored on return.

Source: derived here. -/
theorem stackMaskAt_run (k : Fin 13 ↪ K) (S : Store K) {n : ℕ} (u v w : Fin n)
    (raw : List Bool) (masks : List ℕ) (hraw : bitDecode (α := List ℕ) raw = some masks)
    (h0 : (S (k 0)).length = u.val) (h1 : (S (k 1)).length = v.val)
    (h2 : (S (k 2)).length = w.val) (h3 : (S (k 3)).length = n) (h4 : (S (k 4)).length = n * n)
    (ht : S (k 8) = raw ++ List.replicate (n * n * n) false)
    (he : ∀ i : Fin 13, 5 ≤ i.val → i ≠ 8 → S (k i) = []) :
    Works (stackMaskAt k) (maskAtCost n (S (k 8)).length) S
      (some (audMask masks (u, v) w, S)) := by
  let cap := n * n * n
  let L := (S (k 8)).length
  let P := stackMaskOffset (maskAtOffsetStacks k)
  let Q := peekIndexedFrame (maskAtPeekStacks k)
  let R := consumeMaskOne (k 9)
  let done (bit : Bool) : Program K Bool := bind (clear (k 5)) fun _ => pure bit
  let c₀ := n * (2 * (n * n) + 6) + 4 + (n * (2 * n + 6) + 4 + (2 * n + 2))
  let c₁ := 3 * L + 2 * cap + 5 + ((cap + 1) * (2 * L + 7))
  have hS5 : S (k 5) = [] := he 5 (by decide) (by decide)
  have hS9 : S (k 9) = [] := he 9 (by decide) (by decide)
  obtain ⟨offset, hLen, hp⟩ := stackMaskOffset_run (maskAtOffsetStacks k) S u v w h0 h1 h2 h3 h4
    hS5 (he 6 (by decide) (by decide)) (he 7 (by decide) (by decide))
  let T := update S (k 5) offset
  have hP : Works P c₀ S (some ((), T)) := by
    apply hp.mono
    have hu := Nat.mul_le_mul_right (2 * (n * n) + 6) u.isLt.le
    have hv := Nat.mul_le_mul_right (2 * n + 6) v.isLt.le
    have hw := w.isLt
    dsimp only [c₀]
    omega
  have hT {i : Fin 13} (hi : i ≠ 5) : T (k i) = S (k i) :=
    update_of_ne (k.injective.ne hi) _ _
  have hIdx : (T (k 5)).length = w.val + n * (v.val + n * u.val) := by
    rw [show T (k 5) = offset from update_self _ _ _, hLen, auditMaskIndex_value]
  obtain ⟨payload, hBit, hPayloadLen, hRead⟩ :=
    maskPayload_lookup (maskAtPeekStacks k) T u v w raw masks hraw
      ((hT (by decide)).trans ht) hIdx ((hT (by decide)).trans hS9)
      ((hT (by decide)).trans (he 10 (by decide) (by decide)))
      ((hT (by decide)).trans (he 11 (by decide) (by decide)))
      ((hT (by decide)).trans (he 12 (by decide) (by decide)))
  let U := update T (k 9) payload
  have ho : offset.length < cap := by rw [hLen]; exact (auditMaskIndex n ((u, v), w)).isLt
  have hTL : (T (k 8)).length = L := congrArg List.length (hT (i := 8) (by decide))
  have hTI : (T (k 5)).length = offset.length := congrArg List.length (update_self _ _ _)
  have hQ : Works Q c₁ T (some ((), U)) := by
    change Works Q (3 * (T (k 8)).length + 2 * (T (k 5)).length + 5 +
      ((T (k 5)).length + 1) * (2 * (T (k 8)).length + 7)) T (some ((), U)) at hRead
    apply hRead.mono
    rw [hTL, hTI]
    have hmul : (offset.length + 1) * (2 * L + 7) ≤ (cap + 1) * (2 * L + 7) :=
      Nat.mul_le_mul_right (2 * L + 7) (Nat.add_le_add_right ho.le 1)
    dsimp only [c₁]
    omega
  have hPayloadB : payload.length ≤ L := by
    change payload.length ≤ (T (k 8)).length at hPayloadLen
    rwa [hTL] at hPayloadLen
  have hConsume : update U (k 9) [] = T := by
    have hT9 : T (k 9) = [] := (hT (by decide)).trans hS9
    unfold U
    rw [update_idem, ← hT9, update_eq_self]
  let answer := audMask masks (u, v) w
  have hr := consumeMaskOne_run (k 9) U
  rw [show U (k 9) = payload from update_self _ _ _, hBit, hConsume] at hr
  have hR : Works R (L + 4) U (some (answer, T)) :=
    hr.mono (Nat.add_le_add_right hPayloadB 4)
  have hEnd : update T (k 5) [] = S := by
    unfold T
    rw [update_idem, ← hS5, update_eq_self]
  have hClear := clear_run (k 5) T
  rw [hTI, hEnd] at hClear
  have hD : Works (done answer) (cap + 1 + 1) T (some (answer, S)) :=
    bind_some (q := fun _ : Unit => pure answer) (hClear.mono (Nat.add_le_add_right ho.le 1))
      (pure_run answer S)
  exact bind_some (q := fun _ : Unit => bind Q fun _ => bind R done) hP
    (bind_some (q := fun _ : Unit => bind R done) hQ (bind_some (q := done) hR hD))

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
