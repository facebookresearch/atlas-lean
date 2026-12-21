/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.BinaryFlatParityRepair
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Seven punctured queries for a quadratic word

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.16, p. 140 and §7.5, Algorithm 7.43, p. 246; the binary quadratic and corrupted flat transcripts test the local construction rather than an instance of large-field line interpolation.
-/

open Cslib.CodingTheory.ReedMuller FlatParity MvPolynomial Finset
private abbrev B := ZMod 2
private abbrev W := Fin 4 → B
private def word (v : W) := v 0 * v 1
private lemma valid : word ∈ code B (Fin 4) 2 := mem_code_iff.mpr
  ⟨X 0 * X 1, (totalDegree_mul ..).trans (by simp), fun t ↦ by simp [word]⟩
private def x : W := ![1, 1, 0, 0]
private def slab : Frame 3 4 := by
  let f (i : Fin 3) : (Fin 3 → B) →ₗ[B] B := LinearMap.proj i
  let L : (Fin 3 → B) →ₗ[B] W := LinearMap.pi ![f 0, f 1, f 2, f 0 + f 1]
  exact ⟨L, by change ∀ ⦃a b : Fin 3 → B⦄, L a = L b → a = b; decide⟩
private def corrupted (E : Finset W) (z : W) := word z + if z ∈ E then 1 else 0
private def u : W := ![0, 1, 0, 1]
private def v : W := ![1, 1, 1, 0]
private def off : W := ![1, 1, 0, 1]

-- Flipping the target or a site outside this tilted flat does not change its estimate.
-- One error on the seven queries flips the estimate; two errors there cancel.
example : word x = 1 ∧ decode x slab (corrupted {x, off}) = 1 ∧
    decode x slab (corrupted {x, off, u}) = 0 ∧ decode x slab (corrupted {x, off, u, v}) = 1 := by
  decide
example : ((univ.erase 0).image (fun t ↦ x + slab.val t)).card = 7 ∧
    x ∉ (univ.erase 0).image (fun t ↦ x + slab.val t) := by
  have h := parity x slab word word valid (by decide); exact ⟨h.1, h.2.1⟩

-- For all ordered 3-frames, not just the displayed frame, a single damaged site away
-- from the target changes the estimate with exact probability 7/15.
example : (univ.filter (fun L : Frame 3 4 ↦ decode x L (corrupted {x, u}) ≠ word x)).card * 15 =
    7 * Fintype.card (Frame 3 4) := by
  have E : (univ.erase x).filter (fun z ↦ corrupted {x, u} z ≠ word z) = {u} := by decide
  have h := one_error x word (corrupted {x, u}) valid (k := 3) (by decide) (by rw [E]; decide)
  norm_num only [E, card_singleton, mul_one, Nat.reducePow, Nat.reduceSub] at h; exact h

-- In dimension six, at most two damaged nontarget sites give failure at most 14/63
-- for every quadratic word, with no restriction on the received bit at the target.
example (x : Fin 6 → B) (w y : (Fin 6 → B) → B) (hw : w ∈ code B (Fin 6) 2)
    (hE : ((univ.erase x).filter (fun z ↦ y z ≠ w z)).card ≤ 2) :
    ((univ.filter (fun L : Frame 3 6 ↦ decode x L y ≠ w x)).card : ℚ) /
      Fintype.card (Frame 3 6) ≤ 2 / 9 := by
  have h := (reliability x w y hw (by decide : 2 < 3) (by decide : 3 ≤ 6)).1
  have e : (((univ.erase x).filter (fun z ↦ y z ≠ w z)).card : ℚ) ≤ 2 := by exact_mod_cast hE
  norm_num only [Nat.reducePow, Nat.reduceSub, Nat.cast_mul, Nat.cast_ofNat] at h; linarith
