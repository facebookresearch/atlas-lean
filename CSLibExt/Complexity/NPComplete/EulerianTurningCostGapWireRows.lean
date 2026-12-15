/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostGapWireMachine
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryEmitLoop

/-!
# Emitting all wire rows of a gap

Each gap has one edge per wire, including the two distinct edges which may meet at both
of their endpoints. The increasing wire loop does not identify them when two rows have
the same endpoint data. A separate count copy gives the zero-based wire register.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The ordered endpoints of one wire in the gap. -/
def gapWireRow (left right : LayerAddress) (w : ℕ) : ℕ × ℕ := (left.label w, right.label w)

/-- The increasing list of wire rows in a gap, with repeats kept. -/
def gapWireRows (left right : LayerAddress) (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).map (gapWireRow left right)

/-- The layouts of the two loaded addresses within the larger loop store. -/
def gapRowAddress (right : Bool) (l : Fin 19 ↪ K) : Fin 10 ↪ K :=
  (gapEndpointIndices right).trans ((Fin.castLEEmb (by decide : 16 ≤ 19)).trans l)

/-- The current wire count is loaded by copying, then decrementing, the done register. -/
noncomputable def gapLoadWire (l : Fin 19 ↪ K) : Program K Unit :=
  bind (copy (l 17) (l 6) (l 18)) (fun _ => decrementUnary (l 6))

/-- Load a zero-based index without changing either loop register. -/
theorem gapLoadWire_run (l : Fin 19 ↪ K) (S : Store K) (w : ℕ)
    (hd : S (l 17) = cnt true (w + 1)) (he : S (l 6) = []) (hs : S (l 18) = []) :
    Works (gapLoadWire l) (2 * w + 6) S (some ((), update S (l 6) (cnt true w))) := by
  let T := update S (l 6) (cnt true (w + 1))
  have ne {i j : Fin 19} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hc := addUnary_run (l 17) (l 6) (l 18) (ne (by decide)) (ne (by decide))
    (ne (by decide)) S (w + 1) 0 hd he hs
  rw [Nat.add_zero] at hc
  have h := decrementUnary_run (l 6) T (w + 1) (update_self _ _ _)
  have h' : Works (decrementUnary (l 6)) 2 T (some ((), update S (l 6) (cnt true w))) := by
    simpa only [T, Nat.add_sub_cancel, update_idem] using h
  exact (bind_some (q := fun _ => decrementUnary (l 6)) hc h').mono (by omega)

/-- Emit the current wire and reclaim its zero-based count. -/
noncomputable def emitGapWireAtDone (l : Fin 19 ↪ K) : Program K Unit :=
  bind (gapLoadWire l) fun _ =>
    bind (emitGapWire ((Fin.castLEEmb (by decide : 16 ≤ 19)).trans l)) (fun _ => clear (l 6))

/-- The body for the increasing wire loop changes only its row accumulator. -/
theorem emitGapWireAtDone_run (l : Fin 19 ↪ K) (S : Store K) (left right : LayerAddress)
    (w N : ℕ) (hL : left.Bounded N) (hR : right.Bounded N) (hw : w ≤ N)
    (hl : left.Loaded (gapRowAddress false l) S) (hr : right.Loaded (gapRowAddress true l) S)
    (hd : S (l 17) = cnt true (w + 1)) (he : S (l 6) = []) (hs : S (l 18) = [])
    (hWork : ∀ i : Fin 16, 7 ≤ i.val → i.val < 15 → S (l (Fin.castLE (by decide) i)) = []) :
    Works (emitGapWireAtDone l) (gapWireBound N + 3 * N + 7) S
      (some ((), update S (l 15)
        ((delimit (bitEncode (gapWireRow left right w))).reverse ++ S (l 15)))) := by
  let p := (Fin.castLEEmb (by decide : 16 ≤ 19)).trans l
  let T := update S (l 6) (cnt true w)
  let out := (delimit (bitEncode (gapWireRow left right w))).reverse ++ S (l 15)
  let U := update T (l 15) out
  have ne {i j : Fin 19} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have ht (i : Fin 19) (hi : i ≠ 6) : T (l i) = S (l i) := update_of_ne (ne hi) _ _
  have htL : left.Loaded ((gapEndpointIndices false).trans p) T :=
    ⟨(ht 0 (by decide)).trans hl.1, (ht 1 (by decide)).trans hl.2.1,
      (ht 2 (by decide)).trans hl.2.2⟩
  have htR : right.Loaded ((gapEndpointIndices true).trans p) T :=
    ⟨(ht 3 (by decide)).trans hr.1, (ht 4 (by decide)).trans hr.2.1,
      (ht 5 (by decide)).trans hr.2.2⟩
  have htWork (i : Fin 16) (h : 7 ≤ i.val) (h' : i.val < 15) : T (p i) = [] := by
    let j := Fin.castLE (by decide : 16 ≤ 19) i
    have hn : j ≠ 6 := fun e => by
      have hh := congrArg (fun a : Fin 19 => a.val) e
      change i.val = 6 at hh
      omega
    exact (ht j hn).trans (hWork i h h')
  have hLoad := gapLoadWire_run l S w hd he hs
  have hRow := emitGapWire_run p T left right w N hL hR hw htL htR (update_self _ _ _) htWork
  have ht₁₅ : T (p 15) = S (l 15) := ht 15 (by decide)
  rw [ht₁₅] at hRow
  have hClear := clear_run (l 6) U
  have hu : U (l 6) = cnt true w := (update_of_ne (ne (by decide)) _ _).trans (update_self _ _ _)
  have huLen : (U (l 6)).length = w := by simp [hu, cnt]
  have hStore : update U (l 6) [] = update S (l 15) out := by
    simp only [U, T]
    rw [update_comm (ne (show (15 : Fin 19) ≠ 6 by decide)), update_idem, ← he, update_eq_self]
  rw [huLen, hStore] at hClear
  have h := bind_some (q := fun _ => bind (emitGapWire p) (fun _ => clear (l 6)))
    hLoad (bind_some (q := fun _ => clear (l 6)) hRow hClear)
  exact h.mono (by omega)

/-- Iterate over all wire indices with a read-only left and right address. -/
noncomputable def emitGapWireRows (l : Fin 19 ↪ K) : Program K Unit :=
  forUnary (l 16) (l 17) (emitGapWireAtDone l)

/-- The whole gap traversal prints the edge rows in exact wire order. -/
theorem emitGapWireRows_run (l : Fin 19 ↪ K) (S : Store K) (left right : LayerAddress)
    (n N : ℕ) (hL : left.Bounded N) (hR : right.Bounded N) (hn : n ≤ N)
    (hl : left.Loaded (gapRowAddress false l) S) (hr : right.Loaded (gapRowAddress true l) S)
    (h₀ : S (l 16) = cnt true n) (h₁ : S (l 17) = []) (he : S (l 6) = []) (hs : S (l 18) = [])
    (hWork : ∀ i : Fin 16, 7 ≤ i.val → i.val < 15 → S (l (Fin.castLE (by decide) i)) = []) :
    Works (emitGapWireRows l) (n * (gapWireBound N + 3 * N + 8) + n + 2) S
      (some ((), update S (l 15)
        ((bitEncode (gapWireRows left right n)).reverse ++ S (l 15)))) := by
  let B := gapWireBound N + 3 * N + 7
  let f (w : ℕ) := delimit (bitEncode (gapWireRow left right w))
  have ne {i j : Fin 19} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hBody (i : ℕ) (hi : i < n) (T : Store K) (_ : T (l 16) = cnt true (n - 1 - i))
      (ht : T (l 17) = cnt true (i + 1))
      (hf : ∀ k, k ≠ l 16 → k ≠ l 17 → k ≠ l 15 → T k = S k) :
      Works (emitGapWireAtDone l) B T (some ((), update T (l 15) ((f i).reverse ++ T (l 15)))) := by
    have ht' (j : Fin 19) (hj : j.val < 15 ∨ 18 ≤ j.val) : T (l j) = S (l j) := by
      have hne (k : Fin 19) (hk : 15 ≤ k.val) (hk' : k.val < 18) : j ≠ k := by
        intro h
        have e := congrArg Fin.val h
        omega
      exact hf _ (ne (hne 16 (by decide) (by decide))) (ne (hne 17 (by decide) (by decide)))
        (ne (hne 15 (by decide) (by decide)))
    have htL : left.Loaded (gapRowAddress false l) T :=
      ⟨(ht' 0 (by decide)).trans hl.1, (ht' 1 (by decide)).trans hl.2.1,
        (ht' 2 (by decide)).trans hl.2.2⟩
    have htR : right.Loaded (gapRowAddress true l) T :=
      ⟨(ht' 3 (by decide)).trans hr.1, (ht' 4 (by decide)).trans hr.2.1,
        (ht' 5 (by decide)).trans hr.2.2⟩
    have htWork (j : Fin 16) (hj : 7 ≤ j.val) (hj' : j.val < 15) :
        T (l (Fin.castLE (by decide) j)) = [] :=
      (ht' _ (Or.inl hj')).trans (hWork j hj hj')
    exact emitGapWireAtDone_run l T left right i N hL hR (by omega) htL htR ht
      ((ht' 6 (by decide)).trans he) ((ht' 18 (by decide)).trans hs) htWork
  have h := forUnary_emit_run (l 16) (l 17) (l 15) (ne (by decide)) (ne (by decide))
    (ne (by decide)) (emitGapWireAtDone l) n B S h₀ h₁ f hBody
  have hWord : unaryLoopWord f n = bitEncode (gapWireRows left right n) := by
    have hl (xs : List ℕ) : xs.flatMap f = bitEncode (xs.map (gapWireRow left right)) := by
      induction xs with
      | nil => rfl
      | cons a as ih =>
        change f a ++ as.flatMap f = f a ++ bitEncode (as.map (gapWireRow left right))
        rw [ih]
    exact hl (List.range n)
  rw [hWord] at h
  exact h

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
