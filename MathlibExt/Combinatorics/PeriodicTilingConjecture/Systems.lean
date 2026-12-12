/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Basic
public import Mathlib.Data.ZMod.Defs

/-!
# From an aperiodic system of tiling equations to a single aperiodic tiling equation

Theorem 3.1 of R. Greenfeld and T. Tao, *A counterexample to the periodic tiling conjecture*,
Ann. of Math. 200 (2024): an aperiodic system `A ⊕ F i = G`, `i < M`, of tiling equations yields a
single aperiodic tiling equation in `G × ℤ/2^rℤ`, using a "rigid" partition of `ℤ/2^rℤ`
(Lemma 3.2).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling

open MathlibExt.Combinatorics.PeriodicTilingConjectureWanted.PeriodicTilingConjecture

variable {G : Type*} [AddCommGroup G]

/-- **Concatenating an aperiodic system into one tile** (Greenfeld–Tao, Theorem 3.1). If finite
non-empty sets `F 0, …, F (M - 1)` with `M ≥ 1` form an aperiodic system of tiling equations in
`G`, then some finite non-empty `F' ⊆ G × ℤ/2^rℤ` forms an aperiodic tiling equation. -/
theorem exists_aperiodicTilingEquation_of_system {M : ℕ} (F : Fin M → Set G) (hM : 0 < M)
    (hfin : ∀ i, (F i).Finite) (hne : ∀ i, (F i).Nonempty) (h : IsAperiodicTilingSystem F) :
    ∃ r : ℕ, ∃ F' : Set (G × ZMod (2 ^ r)),
      F'.Finite ∧ F'.Nonempty ∧ IsAperiodicTilingEquation F' := by
  sorry

end MathlibExt.Combinatorics.PeriodicTiling
