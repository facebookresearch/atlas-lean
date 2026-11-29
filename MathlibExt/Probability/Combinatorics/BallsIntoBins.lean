/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Bounds
public import MathlibExt.GameTheory.LoadBalancing
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Real

/-!
# Maximum load of balls into bins

Throw `n` balls independently and uniformly at random into `m` bins. A placement is a function
`f : Fin n → Fin m` (ball `i` lands in bin `f i`), and the uniform law on placements is
`ProbabilityTheory.uniformOn Set.univ`; it is the joint law of any `n` independent uniform
placements (`map_eq_uniformOn`). The load of a bin is the unit-weight case of
`MathlibExt.GameTheory.LoadBalancing.load`, and the maximum load that of `makespan`.

* `load`, `maxLoad`: the load of a bin under a placement and the maximum load over the bins.
* `le_maxLoad_iff`: for `k ≥ 1`, the maximum load is at least `k` exactly when some bin has
  load at least `k`.
* `natCast_load_eq`, `natCast_maxLoad_eq`: the load and the maximum load are the unit-weight
  case of `MathlibExt.GameTheory.LoadBalancing.load` and `makespan`.

The counting and tail bounds complete the packet in later parts of this module.

## References

* M. Mitzenmacher and E. Upfal, *Probability and Computing*, Cambridge University Press, 2005
  (2nd ed. 2017), Section 5.2, Lemma 5.1.
* A. Gupta, *Advanced Algorithms*, lecture notes for CMU 15-850, Fall 2020, Chapter 10.
-/

@[expose] public section

namespace MathlibExt.Probability.Combinatorics.BallsIntoBins

open Finset MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal

/-- **Load of a bin.** For a placement `f : Fin n → Fin m` of `n` balls into `m` bins, the load of
bin `j` is the number of balls `i` with `f i = j`. -/
def load {n m : ℕ} (f : Fin n → Fin m) (j : Fin m) : ℕ :=
  #{i | f i = j}

/-- **Maximum load.** The largest load of a bin under the placement `f`; it is `0` when there are
no bins. -/
def maxLoad {n m : ℕ} (f : Fin n → Fin m) : ℕ :=
  univ.sup (load f)

/-- For `k ≥ 1`, the maximum load is at least `k` exactly when some bin has load at least `k`. -/
theorem le_maxLoad_iff {n m k : ℕ} (hk : 0 < k) (f : Fin n → Fin m) :
    k ≤ maxLoad f ↔ ∃ j, k ≤ load f j := by
  unfold maxLoad
  rw [Finset.le_sup_iff hk]
  simp

/-- The load of a bin is the load of that machine in the load-balancing model with unit task
weights. -/
theorem natCast_load_eq {n m : ℕ} (f : Fin n → Fin m) (j : Fin m) :
    (load f j : ℝ) = MathlibExt.GameTheory.LoadBalancing.load (fun _ => 1) f j := by
  unfold load MathlibExt.GameTheory.LoadBalancing.load
  simp [Finset.sum_const, nsmul_eq_mul]

/-- With at least one bin, the maximum load is the makespan of the placement with unit task
weights. -/
theorem natCast_maxLoad_eq {n m : ℕ} [NeZero m] (f : Fin n → Fin m) :
    (maxLoad f : ℝ) = MathlibExt.GameTheory.LoadBalancing.makespan (fun _ => 1) f := by
  unfold MathlibExt.GameTheory.LoadBalancing.makespan
  apply le_antisymm
  · rcases eq_zero_or_pos (maxLoad f) with h0 | hpos
    · rw [h0, Nat.cast_zero]
      obtain ⟨j₀⟩ := (inferInstance : Nonempty (Fin m))
      have h2 : load f j₀ ≤ univ.sup (load f) := Finset.le_sup (Finset.mem_univ j₀)
      have h3 : univ.sup (load f) = 0 := h0
      have h1 : load f j₀ = 0 := by omega
      calc (0 : ℝ) = ((load f j₀ : ℕ) : ℝ) := by simp [h1]
        _ = MathlibExt.GameTheory.LoadBalancing.load (fun _ => 1) f j₀ :=
          natCast_load_eq f j₀
        _ ≤ _ := Finset.le_sup' _ (Finset.mem_univ j₀)
    · obtain ⟨j, hj⟩ := (le_maxLoad_iff hpos f).mp le_rfl
      have hj' : load f j ≤ maxLoad f := Finset.le_sup (Finset.mem_univ j)
      have heq : load f j = maxLoad f := le_antisymm hj' hj
      calc ((maxLoad f : ℕ) : ℝ) = ((load f j : ℕ) : ℝ) := by rw [heq]
        _ = MathlibExt.GameTheory.LoadBalancing.load (fun _ => 1) f j :=
          natCast_load_eq f j
        _ ≤ _ := Finset.le_sup' _ (Finset.mem_univ j)
  · refine (Finset.sup'_le_iff _ _).mpr ?_
    intro j _
    rw [← natCast_load_eq f j]
    exact Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ j))

end MathlibExt.Probability.Combinatorics.BallsIntoBins
