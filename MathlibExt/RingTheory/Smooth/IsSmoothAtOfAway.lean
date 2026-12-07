/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Smooth.Locus

/-!
# Smoothness at a prime from smoothness of a basic open

Let `B` be an `R`-algebra and `s ∈ B`. If the localization `B_s` is formally smooth over `R`, then
`R → B` is smooth at every prime of `B` not containing `s`
(`Algebra.isSmoothAt_of_formallySmooth_localizationAway`): the localization `B_q` is a localization
of `B_s`, hence formally smooth over it, and formal smoothness is transitive. This is a converse of
Mathlib's `Algebra.IsSmoothAt.exists_notMem_smooth`.
-/

@[expose] public section

namespace Algebra

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- **Smoothness at a prime from smoothness of a basic open.** Let `B` be an `R`-algebra, `s ∈ B`,
and `q` a prime of `B` with `s ∉ q`. If the localization `B_s` is formally smooth over `R`, then
`R → B` is smooth at `q`. -/
theorem isSmoothAt_of_formallySmooth_localizationAway (s : B)
    [FormallySmooth R (Localization.Away s)] (q : Ideal B) [q.IsPrime] (hs : s ∉ q) :
    IsSmoothAt R q := by
  have hle : Submonoid.powers s ≤ q.primeCompl := by
    rintro _ ⟨n, rfl⟩
    exact fun h => hs (Ideal.IsPrime.mem_of_pow_mem ‹_› n h)
  let _ : Algebra (Localization.Away s) (Localization.AtPrime q) :=
    (IsLocalization.lift (M := Submonoid.powers s) (g := algebraMap B (Localization.AtPrime q))
      fun y => IsLocalization.map_units (Localization.AtPrime q) ⟨y.1, hle y.2⟩).toAlgebra
  have : IsScalarTower B (Localization.Away s) (Localization.AtPrime q) :=
    IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.lift_eq _ x).symm
  have : IsScalarTower R (Localization.Away s) (Localization.AtPrime q) :=
    IsScalarTower.of_algebraMap_eq fun r => by
      rw [IsScalarTower.algebraMap_apply R B (Localization.Away s),
        ← IsScalarTower.algebraMap_apply B (Localization.Away s),
        ← IsScalarTower.algebraMap_apply R B]
  have := IsLocalization.isLocalization_of_submonoid_le (Localization.Away s)
    (Localization.AtPrime q) (Submonoid.powers s) q.primeCompl hle
  have : FormallySmooth (Localization.Away s) (Localization.AtPrime q) :=
    FormallySmooth.of_isLocalization (Submonoid.map (algebraMap B (Localization.Away s))
      q.primeCompl)
  exact FormallySmooth.comp R (Localization.Away s) (Localization.AtPrime q)

end Algebra
