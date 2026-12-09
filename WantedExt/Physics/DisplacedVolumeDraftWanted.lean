/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Set MeasureTheory
open scoped NNReal

namespace WantedExt.Physics

/-- **Displaced-volume curve of a watertight hull from its cross-sectional areas.**
The displaced-volume curve of a rigid watertight hull at a fixed orientation, with height
measured upward from its lowest exterior point and top height `H > 0`. The nonnegative profile
`A` is the horizontal cross-sectional area of the entire exterior-enclosed region, including air.
Its values outside `[0, H]` are irrelevant.

Finite piecewise continuity is expressed by a strictly increasing partition from `0` to `H`,
with a continuous extension to each closed piece agreeing with `A` on its interior. Thus finite
one-sided limits are required, while jumps and arbitrary nonnegative values at knots are allowed.

The curve takes admissible waterlines `t ∈ [0, H]` to nonnegative volumes in cubic length units.
Each slice integral is integrable, and the volume is `V(t) = ∫ z in 0..t, A z`.

Source: G. Strang and E. Herman, *Calculus Volume 2*,
[§2.2, “Determining Volumes by Slicing”](https://openstax.org/books/calculus-volume-2/pages/2-2-determining-volumes-by-slicing),
with horizontal slices and the waterline as the upper integration limit. -/
public def_wanted displaced_volume_draft (H : ℝ) (hH : 0 < H) (A : ℝ → ℝ)
    (hA : ∀ z ∈ Icc 0 H, 0 ≤ A z)
    (hpieces : ∃ (n : ℕ) (p : Fin (n + 1) → ℝ),
      StrictMono p ∧ p 0 = 0 ∧ p (Fin.last n) = H ∧
        ∀ i : Fin n, ∃ f : ℝ → ℝ,
          ContinuousOn f (Icc (p i.castSucc) (p i.succ)) ∧
            EqOn A f (Ioo (p i.castSucc) (p i.succ))) :
    {V : Icc (0 : ℝ) H → ℝ≥0 // ∀ t : Icc (0 : ℝ) H,
      IntervalIntegrable A volume 0 t.val ∧
        (V t : ℝ) = ∫ z in (0 : ℝ)..t.val, A z}

end WantedExt.Physics
