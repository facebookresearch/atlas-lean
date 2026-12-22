/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Function.Iterate

/-!
# Backward orbits from finite preimages

A point has a backward orbit only if it has a preimage at every finite
iteration depth. For the converse, assume each point with preimages at all
depths has a finite immediate fiber. Some immediate predecessor must itself
have preimages at all depths: otherwise the finitely many obstructed depths
have a maximum. Iterating this choice constructs compatible predecessors.
The carrier and the other fibers may be infinite.
-/

public section

namespace Function

variable {X : Type*}

/-- The point lies in the image of every finite iterate, without any
compatibility requirement on those preimages. -/
@[expose] def HasDeepPreimages (f : X → X) (x : X) : Prop := ∀ n : ℕ, ∃ y, f^[n] y = x

/-- Mapping a point with preimages at all depths preserves that property. -/
theorem HasDeepPreimages.map {f : X → X} {x : X} (hx : HasDeepPreimages f x) :
    HasDeepPreimages f (f x) := by
  intro n
  obtain ⟨y, hy⟩ := hx n
  refine ⟨f y, ?_⟩
  calc
    f^[n] (f y) = f^[n + 1] y := (iterate_succ_apply f n y).symm
    _ = f (f^[n] y) := iterate_succ_apply' f n y
    _ = f x := congrArg f hy

/-- In a finite immediate fiber, one predecessor retains preimages at all depths. -/
theorem HasDeepPreimages.exists_predecessor {f : X → X} {x : X}
    [Finite {y // f y = x}] (hx : HasDeepPreimages f x) :
    ∃ y, f y = x ∧ HasDeepPreimages f y := by
  classical
  let Fiber := {y // f y = x}
  let : Fintype Fiber := Fintype.ofFinite _
  by_contra missing
  have bad (z : Fiber) : ∃ n : ℕ, ¬ ∃ w, f^[n] w = z.val := by
    have hz : ¬ HasDeepPreimages f z.val := fun h ↦ missing ⟨z.val, z.property, h⟩
    exact not_forall.mp hz
  let cutoff (z : Fiber) := Classical.choose (bad z)
  let depth := Finset.univ.sup cutoff
  obtain ⟨y, hy⟩ := hx (depth + 1)
  let z : Fiber := ⟨f^[depth] y, (iterate_succ_apply' f depth y).symm.trans hy⟩
  have leDepth : cutoff z ≤ depth := Finset.le_sup (f := cutoff) (Finset.mem_univ z)
  have noPreimage : ¬ ∃ w, f^[cutoff z] w = z.val := Classical.choose_spec (bad z)
  apply noPreimage
  have index : cutoff z + (depth - cutoff z) = depth := by omega
  refine ⟨f^[depth - cutoff z] y, ?_⟩
  exact (iterate_add_apply f (cutoff z) (depth - cutoff z) y).symm.trans
    (congrArg (fun n ↦ f^[n] y) index)

/-- A compatible backward history supplies a preimage at each finite depth. -/
theorem hasDeepPreimages_of_backwardOrbit (f : X → X) (h : ℕ → X)
    (step : ∀ n, f (h (n + 1)) = h n) : HasDeepPreimages f (h 0) := by
  intro n
  refine ⟨h n, ?_⟩
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply, step n]; exact ih

/-- Arbitrary-depth preimages extend to a whole backward orbit when immediate
fibers are finite at the points that have arbitrary-depth preimages. -/
theorem exists_backwardOrbit_iff_of_finite_fibers (f : X → X)
    (finite : ∀ z, HasDeepPreimages f z → Finite {y // f y = z}) (x : X) :
    (∃ h : ℕ → X, h 0 = x ∧ ∀ n, f (h (n + 1)) = h n) ↔ HasDeepPreimages f x := by
  constructor
  · rintro ⟨h, rfl, step⟩
    exact hasDeepPreimages_of_backwardOrbit f h step
  · intro hx
    let Core := {z // HasDeepPreimages f z}
    have predecessor (z : Core) : ∃ w : Core, f w.val = z.val := by
      let : Finite {y // f y = z.val} := finite z.val z.property
      obtain ⟨w, hw, deep⟩ := z.property.exists_predecessor
      exact ⟨⟨w, deep⟩, hw⟩
    let path : ℕ → Core := Nat.rec ⟨x, hx⟩ (fun _ z ↦ Classical.choose (predecessor z))
    exact ⟨fun n ↦ (path n).val, rfl, fun n ↦ Classical.choose_spec (predecessor (path n))⟩

end Function
