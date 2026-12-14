/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.LocalizedLattices
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# The standard lattice

For a commutative ring `R` and an element `r` that is a nonzerodivisor, the standard integral
module `R^n ⊆ R[1/r]^n` is a lattice in the sense of `LocalizedLattices.Lattice`: it is the image
of the injective map `R^n → R[1/r]^n`, hence free of rank `n` (so finite, projective and of
constant local rank `n`), its localized inclusion `R[1/r] ⊗ R^n → R[1/r]^n` is the canonical
isomorphism, and it is bounded by `0` (`standardLattice`).
-/

@[expose] public noncomputable section

namespace MathlibExt.LinearAlgebra.LocalizedLattices

open scoped TensorProduct

variable (R : Type) [CommRing R] (r : R) (n : ℕ)

/-- **Localization at a nonzerodivisor is injective.** For a commutative ring $R$ and a
nonzerodivisor $r \in R$, the localization map $R \to R[1/r]$ is injective. -/
theorem algebraMap_injective_of_isRegular {r : R} (hr : IsRegular r) :
    Function.Injective (algebraMap R (FractionRing R r)) :=
  IsLocalization.injective (M := Submonoid.powers r) (FractionRing R r)
    (Submonoid.powers_le.mpr (isRegular_iff_mem_nonZeroDivisors.mp hr))

variable {R r} in
/-- **The standard inclusion is injective.** If $R \to R[1/r]$ is injective, so is the
coordinatewise map $R^n \to R[1/r]^n$. -/
theorem standardMap_injective (h : Function.Injective (algebraMap R (FractionRing R r))) :
    Function.Injective (standardMap R r n) := by
  intro v w hvw
  funext i
  exact h (congrFun hvw i)

variable {R r} in
/-- **The standard lattice is free on the standard basis.** If $R \to R[1/r]$ is injective, the
coordinatewise map identifies $R^n$ with the standard lattice. -/
def standardEquiv (h : Function.Injective (algebraMap R (FractionRing R r))) :
    (Fin n → R) ≃ₗ[R] standard R r n :=
  LinearEquiv.ofInjective (standardMap R r n) (standardMap_injective n h)

variable {R r} in
/-- The identification `standardEquiv` sends a vector of $R^n$ to its image in $R[1/r]^n$. -/
theorem coe_standardEquiv_apply (h : Function.Injective (algebraMap R (FractionRing R r)))
    (v : Fin n → R) : (standardEquiv n h v : Ambient R r n) = standardMap R r n v :=
  rfl

variable {R r} in
/-- **The standard lattice has full rank after inverting `r`.** If $R \to R[1/r]$ is injective,
the localized inclusion $R[1/r] \otimes_R R^n \to R[1/r]^n$ of the standard lattice is
bijective. -/
theorem localizationMap_standard_bijective
    (h : Function.Injective (algebraMap R (FractionRing R r))) :
    Function.Bijective (localizationMap R r n (standard R r n)) := by
  let e : FractionRing R r ⊗[R] standard R r n ≃ₗ[FractionRing R r] Ambient R r n :=
    (LinearEquiv.baseChange R (FractionRing R r) _ _ (standardEquiv n h).symm).trans
      (TensorProduct.piScalarRight R (FractionRing R r) (FractionRing R r) (Fin n))
  have he : localizationMap R r n (standard R r n) = e.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro s v
    obtain ⟨w, rfl⟩ := (standardEquiv n h).surjective v
    funext i
    simp [e, localizationMap, coe_standardEquiv_apply, standardMap, Algebra.smul_def, mul_comm]
  rw [he]
  exact e.bijective

variable {R r} in
/-- **The standard lattice has constant local rank `n`.** If $R \to R[1/r]$ is injective, then
for every prime $\mathfrak p$ of $R$, the localization at $\mathfrak p$ of the standard lattice is
free of rank $n$. -/
theorem standard_hasLocalRank (h : Function.Injective (algebraMap R (FractionRing R r))) :
    HasLocalRank R r n (standard R r n) := by
  intro x
  have : Module.Free R (standard R r n) := Module.Free.of_equiv (standardEquiv n h)
  have : Module.Finite R (standard R r n) := Module.Finite.equiv (standardEquiv n h)
  have : Nontrivial R := ⟨⟨0, 1, fun h01 ↦ x.isPrime.ne_top
    ((Ideal.eq_top_iff_one _).mpr (h01 ▸ x.asIdeal.zero_mem))⟩⟩
  refine ⟨inferInstance, ?_⟩
  rw [Module.finrank_baseChange, ← (standardEquiv n h).finrank_eq, Module.finrank_fin_fun]

variable {R r} in
/-- **The standard lattice.** For a commutative ring $R$ and $r \in R$ with $R \to R[1/r]$
injective, the standard module $R^n \subseteq R[1/r]^n$ as a lattice: free of rank $n$, of full
rank after inverting $r$, and bounded by $0$. -/
def standardLattice (h : Function.Injective (algebraMap R (FractionRing R r))) :
    Lattice R r n where
  module := standard R r n
  finite := Module.Finite.equiv (standardEquiv n h)
  projective := by
    have : Module.Free R (standard R r n) := Module.Free.of_equiv (standardEquiv n h)
    infer_instance
  rank := standard_hasLocalRank n h
  full := localizationMap_standard_bijective n h
  bounded := ⟨0, by simp⟩

end MathlibExt.LinearAlgebra.LocalizedLattices
