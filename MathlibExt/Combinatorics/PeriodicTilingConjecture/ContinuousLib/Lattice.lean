/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.ContinuousLib.RigidCube
public import Mathlib.Data.Pi.Interval

/-!
# Lattices of `ℝ^d` contained in `ℤ^d`

A `ℤ`-lattice `L ⊆ ℝ^d` (discrete and spanning `ℝ^d`) that is contained in the integer lattice
`ℤ^d` pulls back to a subgroup of finite index of `ℤ^d`. This is used in the proof of Theorem 2.1
of R. Greenfeld and T. Tao, *A counterexample to the periodic tiling conjecture*, Ann. of Math.
200 (2024), to turn a periodic continuous tiling set into a periodic discrete one.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling.ContinuousLib

open Set Bornology

variable {d : ℕ}

/-- A `ℤ`-lattice of `ℝ^d` contained in the image of `ℤ^d` pulls back to a subgroup of finite
index of `ℤ^d`. -/
theorem finiteIndex_comap_zcast (L : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology L]
    [IsZLattice ℝ L] (hL : ∀ l ∈ L, ∃ m, zcast m = l) :
    (L.toAddSubgroup.comap (zcast (d := d))).FiniteIndex := by
  set b := (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
  have hspan : Submodule.span ℤ (range b) = L := Module.Basis.ofZLatticeBasis_span ℝ L _
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (ZSpan.fundamentalDomain_isBounded b)
  set S : Set (Fin d → ℤ) := {r | zcast r ∈ ZSpan.fundamentalDomain b}
  have hS : S.Finite := by
    refine (Set.finite_Icc (fun _ : Fin d => -⌈C⌉) (fun _ : Fin d => ⌈C⌉)).subset fun r hr => ?_
    have hn := hC _ hr
    refine ⟨fun j => ?_, fun j => ?_⟩
    · have h1 : |(r j : ℝ)| ≤ C := (norm_le_pi_norm (zcast r) j).trans hn
      have h2 : -(⌈C⌉ : ℝ) ≤ r j := by linarith [Int.le_ceil C, neg_abs_le (r j : ℝ)]
      exact_mod_cast h2
    · have h1 : |(r j : ℝ)| ≤ C := (norm_le_pi_norm (zcast r) j).trans hn
      have h2 : (r j : ℝ) ≤ ⌈C⌉ := by linarith [Int.le_ceil C, le_abs_self (r j : ℝ)]
      exact_mod_cast h2
  have : Finite S := hS.to_subtype
  have : Finite ((Fin d → ℤ) ⧸ L.toAddSubgroup.comap (zcast (d := d))) := by
    refine Finite.of_surjective (fun r : S => (QuotientAddGroup.mk r.1 : _ ⧸ _)) ?_
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H z =>
      have hfl : (ZSpan.floor b (zcast z) : Fin d → ℝ) ∈ L :=
        hspan.le (ZSpan.floor b (zcast z)).2
      obtain ⟨p, hp⟩ := hL _ hfl
      refine ⟨⟨z - p, ?_⟩, ?_⟩
      · change zcast (z - p) ∈ ZSpan.fundamentalDomain b
        rw [map_sub, hp, ← ZSpan.fract_apply]
        exact ZSpan.fract_mem_fundamentalDomain b _
      · change (QuotientAddGroup.mk (z - p) : _ ⧸ _) = QuotientAddGroup.mk z
        rw [QuotientAddGroup.eq, AddSubgroup.mem_comap]
        have : -(z - p) + z = p := by abel
        rw [this, hp]
        exact hfl
  exact AddSubgroup.finiteIndex_of_finite_quotient

end MathlibExt.Combinatorics.PeriodicTiling.ContinuousLib
