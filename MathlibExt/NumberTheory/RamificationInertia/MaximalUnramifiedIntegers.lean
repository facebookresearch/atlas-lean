/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RamificationInertia.FiniteUnramifiedSup
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Unramified.LocalRing

/-!
# The integral closure in the maximal unramified subextension

Let `A` be a discrete valuation ring with fraction field `K` and uniformizer `ϖ`, and `Ω / K` a
field extension such that for every finite intermediate field `E` the integral closure `𝒪_E` of
`A` in `E` is a discrete valuation ring and a finite `A`-module. Write
`K^ur = IntermediateField.maximalUnramifiedSubextension A K Ω`. Then the integral closure of `A`
in `K^ur` is a discrete valuation ring, and `ϖ` is a uniformizer of it
(`IntermediateField.maximalUnramifiedSubextension_integralClosure_properties`).

`K^ur` is the union of the finite unramified intermediate fields, a directed family by
`IntermediateField.IsFiniteUnramified.sup`, so every element of its integral closure lies in some
`𝒪_E` with `E` finite unramified. There the maximal ideal of `A` generates that of `𝒪_E`
(Mathlib's `Algebra.FormallyUnramified.map_maximalIdeal`), so `ϖ` is a uniformizer of `𝒪_E` and
every nonzero element of `𝒪_E` is associated to a power of `ϖ`. These factorizations pass to
the integral closure of `A` in `K^ur`, which is therefore a discrete valuation ring
(`IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization`).

## Main results

* `IntermediateField.maximalUnramifiedSubextension_integralClosure_properties`.

## References

* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft: §1.3.2,
  p. 24.
* J. S. Milne, *Algebraic Number Theory* (v3.08): Theorem 7.38, p. 123; footnote 10, p. 127.
-/

@[expose] public section

namespace IntermediateField

variable {A K Ω : Type*} [CommRing A] [Field K] [Field Ω] [Algebra A K] [Algebra K Ω]
  [Algebra A Ω] [IsScalarTower A K Ω]

-- The inclusion of the integral closure of `A` in `E` into that in `F`, for `E ≤ F`.
private noncomputable def integralClosureInclusion {E F : IntermediateField K Ω} (h : E ≤ F) :
    integralClosure A E →ₐ[A] integralClosure A F :=
  ((IntermediateField.inclusion h).restrictScalars A).mapIntegralClosure

private theorem integralClosureInclusion_injective {E F : IntermediateField K Ω} (h : E ≤ F) :
    Function.Injective (integralClosureInclusion (A := A) h) := by
  intro y z hyz
  exact Subtype.ext (Subtype.ext (congrArg (fun w : integralClosure A F => ((w : F) : Ω)) hyz))

private theorem exists_integralClosureInclusion_eq {E F : IntermediateField K Ω} (h : E ≤ F)
    (r : integralClosure A F) (hr : ((r : F) : Ω) ∈ E) :
    ∃ y : integralClosure A E, integralClosureInclusion (A := A) h y = r := by
  have hint : IsIntegral A (⟨(r : F), hr⟩ : E) := by
    rw [← isIntegral_algHom_iff ((IntermediateField.inclusion h).restrictScalars A)
      (IntermediateField.inclusion h).toRingHom.injective]
    exact r.2
  exact ⟨⟨⟨(r : F), hr⟩, hint⟩, Subtype.ext rfl⟩

-- The base ring maps injectively into the integral closure of `A` in an intermediate field.
private theorem faithfulSMul_integralClosure [IsFractionRing A K] (E : IntermediateField K Ω) :
    FaithfulSMul A (integralClosure A E) := by
  refine (faithfulSMul_iff_algebraMap_injective A _).mpr fun a b hab => ?_
  have h : (algebraMap A E a : E) = algebraMap A E b := congrArg Subtype.val hab
  rw [IsScalarTower.algebraMap_apply A K E, IsScalarTower.algebraMap_apply A K E] at h
  exact IsFractionRing.injective A K ((algebraMap K E).injective h)

private theorem maximalUnramifiedSubextension_eq_iSup :
    maximalUnramifiedSubextension A K Ω =
      ⨆ E : {E : IntermediateField K Ω // IsFiniteUnramified A E}, E.1 := by
  unfold maximalUnramifiedSubextension
  exact iSup_subtype'

variable [IsDomain A] [IsDiscreteValuationRing A] [IsFractionRing A K]


-- For `E` finite unramified, the maximal ideal of `A` generates that of the integral closure of
-- `A` in `E`.
theorem IsFiniteUnramified.map_maximalIdeal {E : IntermediateField K Ω}
    [IsDiscreteValuationRing (integralClosure A E)] [Module.Finite A (integralClosure A E)]
    (hE : IsFiniteUnramified A E) :
    Ideal.map (algebraMap A (integralClosure A E)) (IsLocalRing.maximalIdeal A) =
      IsLocalRing.maximalIdeal (integralClosure A E) := by
  have := faithfulSMul_integralClosure (A := A) E
  have := Algebra.IsIntegral.isLocalHom A (integralClosure A E)
  have := hE.2
  exact Algebra.FormallyUnramified.map_maximalIdeal

-- For `E` finite unramified, a uniformizer of `A` is a uniformizer of the integral closure of `A`
-- in `E`.
theorem IsFiniteUnramified.irreducible_algebraMap {E : IntermediateField K Ω}
    [IsDiscreteValuationRing (integralClosure A E)] [Module.Finite A (integralClosure A E)]
    (hE : IsFiniteUnramified A E) {ϖ : A} (hϖ : Irreducible ϖ) :
    Irreducible (algebraMap A (integralClosure A E) ϖ) := by
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer, ← hE.map_maximalIdeal,
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.map_span,
    Set.image_singleton]

private theorem isFiniteUnramified_bot : IsFiniteUnramified A (⊥ : IntermediateField K Ω) := by
  refine ⟨inferInstance, Algebra.FormallyUnramified.of_surjective
    (Algebra.ofId A (integralClosure A (⊥ : IntermediateField K Ω))) fun y => ?_⟩
  let e : (⊥ : IntermediateField K Ω) ≃ₐ[A] K :=
    (IntermediateField.botEquiv K Ω).restrictScalars A
  obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (K := K)).mp
    ((show IsIntegral A (y : (⊥ : IntermediateField K Ω)) from y.2).map e)
  refine ⟨a, Subtype.ext (e.injective ?_)⟩
  rw [Algebra.ofId_apply, ← ha]
  exact e.commutes a

-- Every element of the maximal unramified subextension lies in a finite unramified intermediate
-- field.
theorem exists_isFiniteUnramified_of_mem_maximalUnramifiedSubextension
    (hD : ∀ E : IntermediateField K Ω, FiniteDimensional K E →
      IsDiscreteValuationRing (integralClosure A E))
    (hF : ∀ E : IntermediateField K Ω, FiniteDimensional K E →
      Module.Finite A (integralClosure A E))
    {x : Ω} (hx : x ∈ maximalUnramifiedSubextension A K Ω) :
    ∃ E : IntermediateField K Ω, IsFiniteUnramified A E ∧ x ∈ E := by
  have : Nonempty {E : IntermediateField K Ω // IsFiniteUnramified A E} :=
    ⟨⟨⊥, isFiniteUnramified_bot⟩⟩
  have hdir : Directed (· ≤ ·)
      (fun E : {E : IntermediateField K Ω // IsFiniteUnramified A E} => E.1) := by
    intro E₁ E₂
    have := hD E₂.1 E₂.2.1
    have := hF E₂.1 E₂.2.1
    exact ⟨⟨E₁.1 ⊔ E₂.1, E₁.2.sup E₂.2⟩, le_sup_left, le_sup_right⟩
  rw [maximalUnramifiedSubextension_eq_iSup, ← SetLike.mem_coe,
    IntermediateField.coe_iSup_of_directed hdir, Set.mem_iUnion] at hx
  obtain ⟨E, hE⟩ := hx
  exact ⟨E.1, E.2, hE⟩

-- Two elements of the integral closure of `A` in the maximal unramified subextension come from
-- the integral closure of `A` in one finite unramified intermediate field.
private theorem exists_common_isFiniteUnramified
    (hD : ∀ E : IntermediateField K Ω, FiniteDimensional K E →
      IsDiscreteValuationRing (integralClosure A E))
    (hF : ∀ E : IntermediateField K Ω, FiniteDimensional K E →
      Module.Finite A (integralClosure A E))
    (r s : integralClosure A (maximalUnramifiedSubextension A K Ω)) :
    ∃ (E : IntermediateField K Ω) (_ : IsFiniteUnramified A E)
      (hle : E ≤ maximalUnramifiedSubextension A K Ω) (y z : integralClosure A E),
      integralClosureInclusion (A := A) hle y = r ∧
        integralClosureInclusion (A := A) hle z = s := by
  obtain ⟨E₁, hE₁, hr⟩ :=
    exists_isFiniteUnramified_of_mem_maximalUnramifiedSubextension hD hF r.1.2
  obtain ⟨E₂, hE₂, hs⟩ :=
    exists_isFiniteUnramified_of_mem_maximalUnramifiedSubextension hD hF s.1.2
  have := hD E₂ hE₂.1
  have := hF E₂ hE₂.1
  have hE := hE₁.sup hE₂
  have hle := le_maximalUnramifiedSubextension hE
  obtain ⟨y, hy⟩ := exists_integralClosureInclusion_eq hle r (le_sup_left (b := E₂) hr)
  obtain ⟨z, hz⟩ := exists_integralClosureInclusion_eq hle s (le_sup_right (a := E₁) hs)
  exact ⟨E₁ ⊔ E₂, hE, hle, y, z, hy, hz⟩

-- A uniformizer of `A` is irreducible in the integral closure of `A` in the maximal unramified
-- subextension.
theorem irreducible_algebraMap_integralClosure_maximalUnramifiedSubextension
    (hD : ∀ E : IntermediateField K Ω, FiniteDimensional K E →
      IsDiscreteValuationRing (integralClosure A E))
    (hF : ∀ E : IntermediateField K Ω, FiniteDimensional K E →
      Module.Finite A (integralClosure A E))
    {ϖ : A} (hϖ : Irreducible ϖ) :
    Irreducible (algebraMap A (integralClosure A (maximalUnramifiedSubextension A K Ω)) ϖ) := by
  have key : ∀ {E : IntermediateField K Ω}, IsFiniteUnramified A E →
      Irreducible (algebraMap A (integralClosure A E) ϖ) := fun {E} hE => by
    have := hD E hE.1
    have := hF E hE.1
    exact hE.irreducible_algebraMap hϖ
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · obtain ⟨u, hu⟩ := hu.exists_right_inv
    obtain ⟨E, hE, hle, -, z, -, hz⟩ :=
      exists_common_isFiniteUnramified hD hF (algebraMap A _ ϖ) u
    apply (key hE).not_isUnit
    refine isUnit_iff_exists_inv.mpr ⟨z, integralClosureInclusion_injective hle ?_⟩
    rw [map_mul, map_one, hz, AlgHom.commutes, hu]
  · obtain ⟨E, hE, hle, y, z, hy, hz⟩ := exists_common_isFiniteUnramified hD hF a b
    have h : algebraMap A (integralClosure A E) ϖ = y * z :=
      integralClosureInclusion_injective hle (by rw [map_mul, hy, hz, AlgHom.commutes, hab])
    rcases (key hE).isUnit_or_isUnit h with h | h
    · left
      rw [← hy]
      exact h.map _
    · right
      rw [← hz]
      exact h.map _

-- The integral closure of `A` in the maximal unramified subextension is a discrete valuation
-- ring.
theorem isDiscreteValuationRing_integralClosure_maximalUnramifiedSubextension
    (hD : ∀ E : IntermediateField K Ω, FiniteDimensional K E →
      IsDiscreteValuationRing (integralClosure A E))
    (hF : ∀ E : IntermediateField K Ω, FiniteDimensional K E →
      Module.Finite A (integralClosure A E)) :
    IsDiscreteValuationRing (integralClosure A (maximalUnramifiedSubextension A K Ω)) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨algebraMap A _ ϖ,
      irreducible_algebraMap_integralClosure_maximalUnramifiedSubextension hD hF hϖ,
      fun {x} hx => ?_⟩
  obtain ⟨E, hE, hle, y, -, hy, -⟩ := exists_common_isFiniteUnramified hD hF x x
  have := hD E hE.1
  have := hF E hE.1
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hx (by rw [← hy, map_zero])
  obtain ⟨n, hn⟩ :=
    IsDiscreteValuationRing.associated_pow_irreducible hy0 (hE.irreducible_algebraMap hϖ)
  refine ⟨n, ?_⟩
  have := (hn.map (integralClosureInclusion (A := A) hle)).symm
  rwa [map_pow, AlgHom.commutes, hy] at this

/-- **The integral closure in the maximal unramified subextension.** Let $A$ be a discrete
valuation ring with fraction field $K$ and uniformizer $\varpi$, and $\Omega/K$ a field extension
such that for every finite intermediate field $E$ the integral closure of $A$ in $E$ is a
discrete valuation ring and a finite $A$-module. Let $K^{\mathrm{ur}}$ be the maximal unramified
subextension of $\Omega/K$ relative to $A$. Then the integral closure of $A$ in
$K^{\mathrm{ur}}$ is a discrete valuation ring, and $\varpi$ is a uniformizer of it. -/
theorem maximalUnramifiedSubextension_integralClosure_properties
    (hD : ∀ E : IntermediateField K Ω, FiniteDimensional K E →
      IsDiscreteValuationRing (integralClosure A E))
    (hF : ∀ E : IntermediateField K Ω, FiniteDimensional K E →
      Module.Finite A (integralClosure A E))
    {ϖ : A} (hϖ : Irreducible ϖ) :
    IsDiscreteValuationRing (integralClosure A (maximalUnramifiedSubextension A K Ω)) ∧
      Irreducible (algebraMap A (integralClosure A (maximalUnramifiedSubextension A K Ω)) ϖ) :=
  ⟨isDiscreteValuationRing_integralClosure_maximalUnramifiedSubextension hD hF,
    irreducible_algebraMap_integralClosure_maximalUnramifiedSubextension hD hF hϖ⟩

end IntermediateField
