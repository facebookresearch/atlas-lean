/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.Galois.InfiniteHilbert90
public import MathlibExt.RepresentationTheory.Homological.ContCohomology.H1Iso
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.RepresentationTheory.Continuous.TopRep
import Mathlib.Tactic

/-!
# Hilbert's Theorem 90 for Galois extensions, in continuous cohomology

Let `L/K` be a Galois extension of fields, finite or infinite, and give `Gal(L/K)` the Krull
topology. For any discrete topology on `Lˣ` (written additively), the Galois action makes `Lˣ` a
topological `Gal(L/K)`-module over `ℤ` (`InfiniteGalois.unitsTopRep`), the action being jointly
continuous (`InfiniteGalois.continuous_unitsContRepresentation`), and its degree-one continuous
cohomology vanishes (`InfiniteGalois.subsingleton_continuousCohomology_one_unitsTopRep`).

The proof combines the description of degree-one continuous cohomology by continuous cocycles
modulo coboundaries (`ContinuousCohomology.h1Equiv`) with the cocycle form of the theorem
(`groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_isLocallyConstant`).

## Main results

* `InfiniteGalois.unitsTopRep`
* `InfiniteGalois.subsingleton_continuousCohomology_one_unitsTopRep`
-/

@[expose] public section

namespace InfiniteGalois

open CategoryTheory ContinuousCohomology groupCohomology IntermediateField

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
  [TopologicalSpace (Additive Lˣ)] [DiscreteTopology (Additive Lˣ)]

/-- The action of `Gal(L/K)` on `Lˣ`, written additively and given a discrete topology, as a
continuous representation over `ℤ`. -/
noncomputable def unitsContRepresentation : ContRepresentation ℤ Gal(L/K) (Additive Lˣ) :=
  .ofMonoidHom
    { toFun σ := ⟨Representation.ofMulDistribMulAction Gal(L/K) Lˣ σ,
        continuous_of_discreteTopology⟩
      map_one' := ContinuousLinearMap.ext fun x ↦
        LinearMap.congr_fun (map_one (Representation.ofMulDistribMulAction Gal(L/K) Lˣ)) x
      map_mul' σ τ := ContinuousLinearMap.ext fun x ↦
        LinearMap.congr_fun (map_mul (Representation.ofMulDistribMulAction Gal(L/K) Lˣ) σ τ) x }

lemma unitsContRepresentation_apply (σ : Gal(L/K)) (x : Additive Lˣ) :
    unitsContRepresentation K L σ x = Additive.ofMul (σ • Additive.toMul x) := rfl

/-- The topological `Gal(L/K)`-module `Lˣ` over `ℤ`, written additively, for a discrete topology
on `Lˣ`. -/
noncomputable abbrev unitsTopRep : TopRep ℤ Gal(L/K) := TopRep.of (unitsContRepresentation K L)

/-- The action of `Gal(L/K)` on the discrete group `Lˣ` is jointly continuous when `L/K` is
integral, the stabilizer of each unit being open in the Krull topology. -/
theorem continuous_unitsContRepresentation [Algebra.IsIntegral K L] :
    Continuous fun p : Gal(L/K) × Additive Lˣ ↦ unitsContRepresentation K L p.1 p.2 := by
  refine continuous_prod_of_discrete_right.2 fun x ↦ continuous_iff_continuousAt.2 fun σ₀ ↦ ?_
  set u : Lˣ := Additive.toMul x
  have hu : IsIntegral K (u : L) := Algebra.IsIntegral.isIntegral _
  have := IntermediateField.adjoin.finiteDimensional hu
  have hU : {σ : Gal(L/K) | σ₀⁻¹ * σ ∈ K⟮(u : L)⟯.fixingSubgroup} ∈ nhds σ₀ :=
    ((IntermediateField.fixingSubgroup_isOpen K⟮(u : L)⟯).preimage
      (continuous_const.mul continuous_id)).mem_nhds (by simp)
  refine ContinuousAt.congr (f := fun _ ↦ unitsContRepresentation K L σ₀ x) continuousAt_const ?_
  filter_upwards [hU] with σ hσ
  have hfix : (σ₀⁻¹ * σ) (u : L) = u :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _
      (IntermediateField.mem_adjoin_simple_self K _)
  change Additive.ofMul (σ₀ • u) = Additive.ofMul (σ • u)
  congr 1
  ext
  change σ₀ (u : L) = σ (u : L)
  calc σ₀ (u : L) = σ₀ ((σ₀⁻¹ * σ) (u : L)) := by rw [hfix]
    _ = σ (u : L) := by rw [← AlgEquiv.mul_apply, mul_inv_cancel_left]

/-- **Hilbert's Theorem 90 for Galois extensions.** Let `L/K` be a Galois extension of fields,
finite or infinite, and `G = Gal(L/K)` its Galois group, a profinite group with the Krull
topology. The multiplicative group `Lˣ` is a discrete `G`-module (`unitsTopRep K L`, for a discrete
topology on `Lˣ`, written additively), and `H¹(G, Lˣ) = 1` for the continuous cohomology of `G`. -/
theorem subsingleton_continuousCohomology_one_unitsTopRep [IsGalois K L] :
    Subsingleton (continuousCohomology 1 (unitsTopRep K L)).toModuleCat := by
  have : DiscreteTopology (unitsTopRep K L) := inferInstanceAs (DiscreteTopology (Additive Lˣ))
  have h : Continuous fun p : Gal(L/K) × unitsTopRep K L ↦ (unitsTopRep K L).ρ p.1 p.2 :=
    continuous_unitsContRepresentation K L
  rw [(h1Equiv h).toEquiv.subsingleton_congr]
  apply Submodule.Quotient.subsingleton_iff.2
  rw [eq_top_iff]
  rintro ⟨f, hf⟩ -
  rw [Submodule.mem_comap, Submodule.subtype_apply]
  set F : Gal(L/K) → Lˣ := fun σ ↦ @Additive.toMul Lˣ (f σ)
  have hcoc : IsMulCocycle₁ F := fun σ τ ↦ by
    have := (mem_oneCocycles_iff _ f).1 hf σ τ
    change @Additive.toMul Lˣ (f (σ * τ)) =
      σ • @Additive.toMul Lˣ (f τ) * @Additive.toMul Lˣ (f σ)
    rw [this, mul_comm]
    rfl
  have hlc : IsLocallyConstant F :=
    ((IsLocallyConstant.iff_continuous _).2 f.continuous).comp _
  obtain ⟨y, hy⟩ := isMulCoboundary₁_of_isMulCocycle₁_of_isLocallyConstant F hcoc hlc
  refine ⟨Additive.ofMul y, fun σ ↦ ?_⟩
  change f σ = @Additive.ofMul Lˣ (σ • y / y)
  rw [hy σ]
  rfl

end InfiniteGalois
