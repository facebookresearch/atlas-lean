/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Backward orbits in a compact invariant set

For a continuous map on a Hausdorff space, let `K` be compact and forward
invariant. A point in every iterate image of `K` has a predecessor in that
same intersection. To find it, intersect its one-step fiber with each
iterate image; the resulting nested compact sets are nonempty. The map
carries the intersection onto itself, and those are exactly the points
with a backward orbit staying in `K`. Neither the ambient space nor the
map's fibers need to be finite, and the ambient space need not be compact.
-/

public section

namespace Function

variable {X : Type*}

private theorem iterateImage_succ_subset (f : X → X) (K : Set X) (maps : Set.MapsTo f K K)
    (n : ℕ) : f^[n + 1] '' K ⊆ f^[n] '' K := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨f y, maps hy, (iterate_succ_apply f n y).symm⟩

variable [TopologicalSpace X] [T2Space X]

/-- The intersection of all iterate images of a compact invariant set is
itself mapped onto, even when the original map is not surjective. -/
theorem image_iInter_iterate_image_eq (f : X → X) (continuous : Continuous f) (K : Set X)
    (compact : IsCompact K) (maps : Set.MapsTo f K K) :
    f '' (⋂ n : ℕ, f^[n] '' K) = ⋂ n : ℕ, f^[n] '' K := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    apply Set.mem_iInter.mpr
    intro n
    obtain ⟨y, hy, eq⟩ := Set.mem_iInter.mp hx n
    refine ⟨f y, maps hy, ?_⟩
    calc
      f^[n] (f y) = f^[n + 1] y := (iterate_succ_apply f n y).symm
      _ = f (f^[n] y) := iterate_succ_apply' f n y
      _ = f x := congrArg f eq
  · intro x hx
    let candidates (n : ℕ) : Set X := f^[n] '' K ∩ {y | f y = x}
    have nested (n : ℕ) : candidates (n + 1) ⊆ candidates n :=
      fun _ h ↦ ⟨iterateImage_succ_subset f K maps n h.1, h.2⟩
    have existsAt (n : ℕ) : (candidates n).Nonempty := by
      obtain ⟨y, hy, eq⟩ := Set.mem_iInter.mp hx (n + 1)
      exact ⟨f^[n] y, ⟨⟨y, hy, rfl⟩, (iterate_succ_apply' f n y).symm.trans eq⟩⟩
    have fiberClosed : IsClosed {y | f y = x} := isClosed_eq continuous continuous_const
    have compactAt (n : ℕ) : IsCompact (candidates n) :=
      (compact.image (continuous.iterate n)).inter_right fiberClosed
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      candidates nested existsAt (compactAt 0) (fun n ↦ (compactAt n).isClosed)
    have each (n : ℕ) : y ∈ candidates n := Set.mem_iInter.mp hy n
    exact ⟨y, Set.mem_iInter.mpr (fun n ↦ (each n).1), (each 0).2⟩

/-- In a compact forward-invariant set, finite-depth preimages in the set
are sufficient for one compatible backward history staying in the set. -/
theorem exists_backwardOrbit_mem_iff (f : X → X) (continuous : Continuous f) (K : Set X)
    (compact : IsCompact K) (maps : Set.MapsTo f K K) (x : X) :
    (∃ h : ℕ → X, h 0 = x ∧ (∀ n, h n ∈ K) ∧ ∀ n, f (h (n + 1)) = h n) ↔
      x ∈ ⋂ n : ℕ, f^[n] '' K := by
  constructor
  · rintro ⟨h, rfl, stays, step⟩
    apply Set.mem_iInter.mpr
    intro n
    refine ⟨h n, stays n, ?_⟩
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply, step n]; exact ih
  · intro hx
    let Core := ⋂ n : ℕ, f^[n] '' K
    have fullImage : f '' Core = Core := image_iInter_iterate_image_eq f continuous K compact maps
    have predecessor (z : Core) : ∃ w : Core, f w.val = z.val := by
      have above : z.val ∈ f '' Core := fullImage.symm ▸ z.property
      obtain ⟨w, hw, eq⟩ := above
      exact ⟨⟨w, hw⟩, eq⟩
    let path : ℕ → Core := Nat.rec ⟨x, hx⟩ (fun _ z ↦ Classical.choose (predecessor z))
    refine ⟨fun n ↦ (path n).val, rfl, ?_, fun n ↦
      Classical.choose_spec (predecessor (path n))⟩
    intro n
    have h0 := Set.mem_iInter.mp (path n).property 0
    simpa only [iterate_zero, Set.image_id] using h0

end Function
