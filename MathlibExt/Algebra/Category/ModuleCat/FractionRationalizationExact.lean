/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Rationalization and torsion exact sequences

For a fraction-ring algebra `K` of `R`, the kernel of `m ↦ 1 ⊗ m` is
`Submodule.torsion R M`. The induced map on the torsion quotient is injective
and has the same range. These maps give the short exact sequences
`0 → torsion(M) → M → M/torsion → 0` and
`0 → M/torsion → K ⊗[R] M → coker(map) → 0`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open nonZeroDivisors
open scoped TensorProduct

universe uR uK w

namespace ModuleCat.FractionRationalization

variable {R : Type uR} [CommRing R] {K : Type uK} [CommRing K]
  [Algebra R K] [IsFractionRing R K]
  (M : Type (max uK w)) [AddCommGroup M] [Module R M]

/-- The rationalization map `m ↦ 1 ⊗ m`. -/
def map : M →ₗ[R] K ⊗[R] M := TensorProduct.mk R K M 1

/-- The kernel of rationalization is the torsion submodule. -/
theorem ker_map : LinearMap.ker (map (R := R) (K := K) M) = Submodule.torsion R M := by
  ext m
  change map (R := R) (K := K) M m = 0 ↔ ∃ a : R⁰, a • m = 0
  exact IsLocalizedModule.eq_zero_iff (nonZeroDivisors R) (map (R := R) (K := K) M)

/-- Rationalization factored through the torsion quotient. -/
def reducedMap : M ⧸ Submodule.torsion R M →ₗ[R] K ⊗[R] M :=
  (Submodule.torsion R M).liftQ (map (R := R) (K := K) M) (by
    rw [ker_map]
    exact le_rfl)

/-- The quotient factor composes to the rationalization map. -/
theorem reducedMap_comp_mkQ :
    (reducedMap (R := R) (K := K) M).comp (Submodule.torsion R M).mkQ =
      map (R := R) (K := K) M :=
  Submodule.liftQ_mkQ _ _ _

/-- The torsion quotient embeds into the tensor rationalization. -/
theorem reducedMap_injective : Function.Injective (reducedMap (R := R) (K := K) M) := by
  apply LinearMap.ker_eq_bot.mp
  exact Submodule.ker_liftQ_eq_bot' _ _ (ker_map (R := R) (K := K) M).symm

/-- Factoring through the torsion quotient preserves the range. -/
theorem range_reducedMap : LinearMap.range (reducedMap (R := R) (K := K) M) =
    LinearMap.range (map (R := R) (K := K) M) :=
  Submodule.range_liftQ _ _ _

/-- The torsion submodule is a torsion module. -/
theorem torsion_isTorsion : Module.IsTorsion R (Submodule.torsion R M) :=
  Submodule.torsion_isTorsion R M

/-- Clearing localization denominators gives an annihilator for every cokernel class. -/
theorem cokernel_isTorsion : Module.IsTorsion R
    ((K ⊗[R] M) ⧸ LinearMap.range (map (R := R) (K := K) M)) := by
  intro q
  refine Submodule.Quotient.induction_on q ?_
  intro x
  obtain ⟨⟨m, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors R)
    (map (R := R) (K := K) M) x
  refine ⟨s, ?_⟩
  let pi := (LinearMap.range (map (R := R) (K := K) M)).mkQ
  change (s : R) • pi x = 0
  calc
    (s : R) • pi x = pi ((s : R) • x) := (pi.map_smul _ _).symm
    _ = pi (map (R := R) (K := K) M m) := congrArg pi hs
    _ = 0 := by
      change map (R := R) (K := K) M m ∈ LinearMap.ker pi
      rw [Submodule.ker_mkQ]
      exact ⟨m, rfl⟩

/-- The short complex of the torsion inclusion and quotient. -/
def torsionSequence : ShortComplex (ModuleCat.{max uK w} R) := by
  exact ShortComplex.mk
    (ModuleCat.ofHom (Submodule.torsion R M).subtype)
    (ModuleCat.ofHom (Submodule.torsion R M).mkQ) (by
      apply ModuleCat.hom_ext
      exact LinearMap.range_le_ker_iff.mp (by simp))

/-- The torsion inclusion and quotient form a short exact sequence. -/
theorem torsionSequence_shortExact : (torsionSequence (R := R) M).ShortExact where
  exact := by
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    change Function.Exact (Submodule.torsion R M).subtype (Submodule.torsion R M).mkQ
    exact LinearMap.exact_iff.mpr (by simp)
  mono_f := ModuleCat.mono_iff_injective _ |>.mpr (Submodule.torsion R M).subtype_injective
  epi_g := ModuleCat.epi_iff_surjective _ |>.mpr (Submodule.torsion R M).mkQ_surjective

/-- The short complex of the quotient embedding and cokernel projection. -/
def rationalSequence : ShortComplex (ModuleCat.{max uK w} R) := by
  exact ShortComplex.mk
    (ModuleCat.ofHom (reducedMap (R := R) (K := K) M))
    (ModuleCat.ofHom (LinearMap.range (map (R := R) (K := K) M)).mkQ) (by
      apply ModuleCat.hom_ext
      exact LinearMap.range_le_ker_iff.mp (le_of_eq
        ((range_reducedMap (R := R) (K := K) M).trans (Submodule.ker_mkQ _).symm)))

/-- The quotient embedding and cokernel projection form a short exact sequence. -/
theorem rationalSequence_shortExact : (rationalSequence (R := R) (K := K) M).ShortExact where
  exact := by
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    change Function.Exact (reducedMap (R := R) (K := K) M)
      (LinearMap.range (map (R := R) (K := K) M)).mkQ
    exact LinearMap.exact_iff.mpr (by rw [Submodule.ker_mkQ, range_reducedMap])
  mono_f := ModuleCat.mono_iff_injective _ |>.mpr (reducedMap_injective (R := R) (K := K) M)
  epi_g := ModuleCat.epi_iff_surjective _ |>.mpr (LinearMap.range (map (R := R) (K := K) M)).mkQ_surjective

end ModuleCat.FractionRationalization
