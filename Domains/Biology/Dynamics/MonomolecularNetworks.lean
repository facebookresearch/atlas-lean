/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Monomolecular networks are not nondegenerately multistationary

For a reaction network in which every reactant complex is either zero or a single
species with coefficient one, each mass-action monomial is affine: the sum of its linear
part `monoLin` and its constant part `reactConst` (`monomial_eq`). Hence the mass-action
vector field is the affine map `fieldLin + fieldConst` (`field_affine`), where `reactLin`
scales `monoLin` by the coefficient vector `coeffVec`; its Fréchet derivative is the
continuous linear map `fieldLin` (`field_fderiv`), and the difference of two steady
states is killed by `fieldLin` (`field_sub`). A vector of the stoichiometric subspace
killed by `fieldLin` is zero as soon as `fieldLin` maps that subspace onto itself
(`eq_zero_of_mem_of_map_eq`), since a surjective endomorphism of a finite-dimensional
space is injective.

## Main results

* `Domains.Biology.Dynamics.MonomolecularNetworks.eq_of_pos_nondegenerate_steadyState`:
  two positive nondegenerate steady states in the same stoichiometric compatibility
  class of a monomolecular network are equal.

Source: E. Gross, H. Harrington, N. Meshkat and A. Shiu, "Joining and decomposing reaction
networks", Journal of Mathematical Biology (2020), Section 5, Definitions 5.1–5.2 and
Proposition 5.3, `https://doi.org/10.1007/s00285-020-01477-y`.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.MonomolecularNetworks

open MathlibExt.Biology.Dynamics.ComplexBalanced

/-- Linear part of the mass-action monomial of reaction `r`: `z ↦ ∑ t, src r t * z t`.
For a monomolecular reaction this is the nonconstant part of the monomial. -/
private noncomputable def monoLin {S ρ : Type*} [Fintype S] (N : ReactionNetwork S ρ)
    (r : ρ) : (S → ℝ) →L[ℝ] ℝ :=
  ∑ t, (N.src r t : ℝ) • ContinuousLinearMap.proj t

/-- Coefficient vector of reaction `r`: `s ↦ k r * (prod r s - src r s)`. -/
private def coeffVec {S ρ : Type*} (N : ReactionNetwork S ρ) (k : ρ → ℝ) (r : ρ) :
    S → ℝ :=
  fun s => k r * ((N.prod r s : ℝ) - N.src r s)

/-- Linear part of the mass-action contribution of reaction `r`. -/
private noncomputable def reactLin {S ρ : Type*} [Fintype S] (N : ReactionNetwork S ρ)
    (k : ρ → ℝ) (r : ρ) : (S → ℝ) →L[ℝ] (S → ℝ) :=
  (monoLin N r).smulRight (coeffVec N k r)

/-- Linear part of the mass-action field: the sum over reactions of `reactLin`. -/
private noncomputable def fieldLin {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (k : ρ → ℝ) : (S → ℝ) →L[ℝ] (S → ℝ) :=
  ∑ r, reactLin N k r

/-- Constant part of the mass-action monomial of reaction `r`, evaluated at `0`:
`1` for the zero complex and `0` for a single-species reactant. -/
private def reactConst {S ρ : Type*} [Fintype S] (N : ReactionNetwork S ρ) (r : ρ) : ℝ :=
  ∏ t, (0 : ℝ) ^ N.src r t

/-- Constant part of the mass-action field. -/
private def fieldConst {S ρ : Type*} [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    (k : ρ → ℝ) : S → ℝ :=
  ∑ r, reactConst N r • coeffVec N k r

/-- A monomolecular reaction monomial is the sum of its linear and constant parts. -/
private theorem monomial_eq {S ρ : Type*} [Fintype S] (N : ReactionNetwork S ρ) (r : ρ)
    (hr : (∀ s, N.src r s = 0) ∨
      ∃ s, N.src r s = 1 ∧ ∀ t, t ≠ s → N.src r t = 0)
    (z : S → ℝ) :
    (∏ s', z s' ^ N.src r s') = (monoLin N r) z + reactConst N r := by
  rcases hr with h0 | ⟨t, ht1, ht0⟩
  · have hM : (∏ s', z s' ^ N.src r s') = 1 := by simp [h0]
    have hL : (monoLin N r) z = 0 := by simp [monoLin, h0]
    have hC : reactConst N r = 1 := by simp [reactConst, h0]
    rw [hM, hL, hC, zero_add]
  · have hM : (∏ s', z s' ^ N.src r s') = z t := by
      have h : (∏ s', z s' ^ N.src r s') = z t ^ N.src r t :=
        Finset.prod_eq_single (s := Finset.univ)
          (f := fun s' => z s' ^ N.src r s') t
          (fun s _ hs => by rw [ht0 s hs, pow_zero])
          (by intro ht; simp at ht)
      rw [ht1, pow_one] at h
      exact h
    have hL : (monoLin N r) z = z t := by
      have happ : (monoLin N r) z = ∑ s, (N.src r s : ℝ) * z s := by
        simp [monoLin, smul_eq_mul]
      rw [happ]
      have hsingle : (∑ s, (N.src r s : ℝ) * z s) = (N.src r t : ℝ) * z t :=
        Finset.sum_eq_single (s := Finset.univ)
          (f := fun s => (N.src r s : ℝ) * z s) t
          (fun s _ hs => by rw [ht0 s hs, Nat.cast_zero, zero_mul])
          (by intro ht; simp at ht)
      rw [hsingle, ht1, Nat.cast_one, one_mul]
    have hC : reactConst N r = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t) (by rw [ht1, pow_one])
    rw [hM, hL, hC, add_zero]

/-- The mass-action field of a monomolecular network is affine. -/
private theorem field_affine {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ)
    (hreactant : ∀ r, (∀ s, N.src r s = 0) ∨
      ∃ s, N.src r s = 1 ∧ ∀ t, t ≠ s → N.src r t = 0)
    (k : ρ → ℝ) (z : S → ℝ) :
    N.massActionField k z = fieldLin N k z + fieldConst N k := by
  funext s
  have hR : ∀ r ∈ Finset.univ,
      k r * (∏ s', z s' ^ N.src r s') * ((N.prod r s : ℝ) - N.src r s) =
      (reactLin N k r) z s + reactConst N r * coeffVec N k r s := by
    intro r _
    have happ : (reactLin N k r) z s = (monoLin N r) z * coeffVec N k r s := by
      simp [reactLin, smul_eq_mul]
    rw [monomial_eq N r (hreactant r) z, happ]
    simp only [coeffVec]
    ring
  calc N.massActionField k z s
      = ∑ r, k r * (∏ s', z s' ^ N.src r s') * ((N.prod r s : ℝ) - N.src r s) := rfl
    _ = ∑ r, ((reactLin N k r) z s + reactConst N r * coeffVec N k r s) :=
        Finset.sum_congr rfl hR
    _ = (fieldLin N k z + fieldConst N k) s := by
        simp [fieldLin, fieldConst, smul_eq_mul, ← Finset.sum_add_distrib]

/-- The Fréchet derivative of the mass-action field is its linear part. -/
private theorem field_fderiv {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ)
    (hreactant : ∀ r, (∀ s, N.src r s = 0) ∨
      ∃ s, N.src r s = 1 ∧ ∀ t, t ≠ s → N.src r t = 0)
    (k : ρ → ℝ) (x : S → ℝ) :
    fderiv ℝ (N.massActionField k) x = fieldLin N k := by
  have heq : N.massActionField k = fun z => fieldLin N k z + fieldConst N k :=
    funext (fun z => field_affine N hreactant k z)
  rw [heq]
  exact ((fieldLin N k).hasFDerivAt.add_const _).fderiv

/-- The difference of two values of the field is the linear part applied to the
difference. -/
private theorem field_sub {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ)
    (hreactant : ∀ r, (∀ s, N.src r s = 0) ∨
      ∃ s, N.src r s = 1 ∧ ∀ t, t ≠ s → N.src r t = 0)
    (k : ρ → ℝ) (x y : S → ℝ) :
    N.massActionField k x - N.massActionField k y = fieldLin N k (x - y) := by
  rw [field_affine N hreactant k x, field_affine N hreactant k y, map_sub]
  abel

/-- A vector of the stoichiometric subspace killed by the linear part is zero when the
linear part maps that subspace onto itself. -/
private theorem eq_zero_of_mem_of_map_eq {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (k : ρ → ℝ) {z : S → ℝ}
    (hz : z ∈ N.stoichiometricSubspace)
    (h0 : (fieldLin N k).toLinearMap z = 0)
    (hmap : N.stoichiometricSubspace.map (fieldLin N k).toLinearMap =
      N.stoichiometricSubspace) :
    z = 0 := by
  set D : (S → ℝ) →ₗ[ℝ] (S → ℝ) := (fieldLin N k).toLinearMap
  set T := N.stoichiometricSubspace
  have hmem : ∀ w ∈ T, D w ∈ T :=
    fun w hw => Submodule.map_le_iff_le_comap.mp hmap.le hw
  set ψ : ↥T →ₗ[ℝ] ↥T :=
    LinearMap.codRestrict T (D.domRestrict T) (fun w => hmem w w.2)
  have hsurj : Function.Surjective ψ := by
    intro w
    have hw : (w : S → ℝ) ∈ T.map D := by
      rw [hmap]
      exact w.2
    obtain ⟨v, hv, hvv⟩ := Submodule.mem_map.mp hw
    exact ⟨⟨v, hv⟩, Subtype.ext hvv⟩
  have hinj : Function.Injective ψ := LinearMap.injective_iff_surjective.mpr hsurj
  have hψz : ψ ⟨z, hz⟩ = 0 := Subtype.ext h0
  have h2 : (⟨z, hz⟩ : ↥T) = 0 := hinj (hψz.trans (map_zero ψ).symm)
  exact congrArg Subtype.val h2

/-- **Monomolecular networks are not nondegenerately multistationary**
(Gross–Harrington–Meshkat–Shiu 2020, Proposition 5.3). For a reaction network with finitely
many species and reactions, suppose every reactant complex is either zero or a single species
with coefficient one. For any positive rate constants, two positive nondegenerate steady
states in the same stoichiometric compatibility class are equal. Nondegeneracy means that the
image of the derivative restricted to the stoichiometric subspace is that subspace.
The finiteness assumptions express the finite reaction networks of the source.

Source: E. Gross, H. Harrington, N. Meshkat and A. Shiu, "Joining and decomposing reaction
networks", Journal of Mathematical Biology (2020), Section 5, Definitions 5.1–5.2 and
Proposition 5.3, https://doi.org/10.1007/s00285-020-01477-y. -/
public theorem eq_of_pos_nondegenerate_steadyState {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ)
    (hreactant : ∀ r, (∀ s, N.src r s = 0) ∨
      ∃ s, N.src r s = 1 ∧ ∀ t, t ≠ s → N.src r t = 0)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {x y : S → ℝ}
    (hx : ∀ s, 0 < x s) (hy : ∀ s, 0 < y s)
    (hxy : x - y ∈ N.stoichiometricSubspace)
    (hxe : N.massActionField k x = 0) (hye : N.massActionField k y = 0)
    (hxnd : N.stoichiometricSubspace.map (fderiv ℝ (N.massActionField k) x).toLinearMap =
      N.stoichiometricSubspace)
    (hynd : N.stoichiometricSubspace.map (fderiv ℝ (N.massActionField k) y).toLinearMap =
      N.stoichiometricSubspace) :
    x = y := by
  -- The affine argument below needs only nondegeneracy at `x`; rate and state
  -- positivity and nondegeneracy at `y` are part of the pinned interface.
  have _ := hk
  have _ := hx
  have _ := hy
  have _ := hynd
  have hderiv : fderiv ℝ (N.massActionField k) x = fieldLin N k :=
    field_fderiv N hreactant k x
  have h0 : (fieldLin N k).toLinearMap (x - y) = 0 := by
    have hsub := field_sub N hreactant k x y
    rw [hxe, hye, sub_zero] at hsub
    exact hsub.symm
  have hmap : N.stoichiometricSubspace.map (fieldLin N k).toLinearMap =
      N.stoichiometricSubspace := by
    rw [← hderiv]
    exact hxnd
  have hxy0 : x - y = 0 :=
    eq_zero_of_mem_of_map_eq N k (z := x - y) hxy h0 hmap
  exact sub_eq_zero.mp hxy0

end Domains.Biology.Dynamics.MonomolecularNetworks
