/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic

/-! # Total mass and first vertical moment of a loading record -/

namespace WantedExt.Physics

/-- A loading record has hull mass `M_h > 0`, hull height `z_h`, and a finite, possibly empty
list of payload mass-height pairs with nonnegative masses. All heights are signed distances
from one fixed datum plane along its unit normal, pointing up when the hull is upright and
level, in common length and mass units. The hull height is its empty center-of-mass height;
positive-mass payload heights are their center-of-mass heights. Negative heights and arbitrary
heights for zero-mass payloads are allowed.

The requested data are the accumulators `A k = (M_k, S_k)` for `0 ≤ k ≤ n`, together with the
final total mass and first vertical moment `(M, S) = A n`. Each prefix is computed by a left
fold starting at `(M_h, M_h * z_h)` and adding `(m, m * z)` for each payload `(m, z)`.
Thus each step has nondecreasing mass, and every accumulator has mass at least `M_h` and
strictly positive. In particular, the final mass is positive and nonzero, so `S / M` has a
nonzero denominator. The first moment is measured in mass times length.

Source: S. Ling, J. Sanny and W. Moebs, *University Physics Volume 1*,
[§9.6, “Center of Mass”](https://openstax.org/books/university-physics-volume-1/pages/9-6-center-of-mass),
Eqs. (9.19) and (9.32), with the freely chosen origin described in “Calculating the Center
of Mass”. The fold accumulates the total mass and the numerator of the vertical
center-of-mass coordinate one entry at a time. -/
public def_wanted loading_record_mass_and_moment (M_h z_h : ℝ) (hHull : 0 < M_h)
    (payloads : List (ℝ × ℝ)) (hPayloads : ∀ p ∈ payloads, 0 ≤ p.1) :
    { result : (Fin (payloads.length + 1) → ℝ × ℝ) × (ℝ × ℝ) //
      let A := result.1
      let M := result.2.1
      let S := result.2.2
      (∀ k : Fin (payloads.length + 1),
        A k = (payloads.take k.val).foldl
          (fun acc p => (acc.1 + p.1, acc.2 + p.1 * p.2)) (M_h, M_h * z_h)) ∧
      A 0 = (M_h, M_h * z_h) ∧
      (∀ k : Fin payloads.length,
        A k.succ = ((A k.castSucc).1 + payloads[k.val].1,
          (A k.castSucc).2 + payloads[k.val].1 * payloads[k.val].2)) ∧
      (M, S) = A (Fin.last payloads.length) ∧
      (∀ k : Fin payloads.length, (A k.castSucc).1 ≤ (A k.succ).1) ∧
      (∀ k : Fin (payloads.length + 1), M_h ≤ (A k).1 ∧ 0 < (A k).1) ∧
      0 < M ∧ M ≠ 0 }

end WantedExt.Physics
