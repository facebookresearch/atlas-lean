/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Basic.Complex.BigOperators

/-!
# Invariant sesquilinear forms and self-adjoint averages

Let `ρ` be a representation of a finite group `G` on a finite-dimensional complex vector
space `V`. Averaging the coordinate form `x, y ↦ ∑ i, x i * conj (y i)` of a basis over `G`
gives a sesquilinear form `B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ` that is anisotropic (`B x x = 0` only for
`x = 0`) and `G`-invariant (`exists_invariant_sesqForm`).

For any `G`-invariant form `B` and any subgroup `S`, the average
`Representation.averageMap (ρ.comp S.subtype)` over `S` is `B`-self-adjoint
(`isAdjointPair_averageMap_comp_subtype`). Mathlib's `Representation.isProj_averageMap`
says that this average is a projection onto the `S`-invariant vectors.

These are the inputs of a projection proof of the statement on fixed vectors of commuting
subgroups (Corato Zanarella, *Atkin-Lehner Theory*, Theorem 4.6). That statement is used in
Carlton's proof of the Atkin-Lehner lemma (arXiv:math/9903131, Theorem 1). The proof here
replaces the tensor-product argument of the sources with self-adjoint projections, so it
needs no positivity and no decomposition into irreducibles: only anisotropy and invariance.
-/

@[expose] public section

namespace Representation

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

-- The coordinate form `x, y ↦ ∑ i, x i * conj (y i)` of a basis.
private noncomputable def basisSesqForm {n : Type*} [Fintype n] (b : Module.Basis n ℂ V) :
    V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
    (fun x y => ∑ i, b.repr x i * starRingEnd ℂ (b.repr y i))
    (fun _ _ _ => by simp [add_mul, Finset.sum_add_distrib])
    (fun _ _ _ => by simp [Finset.mul_sum, mul_assoc])
    (fun _ _ _ => by simp [mul_add, Finset.sum_add_distrib])
    (fun _ _ _ => by simp [Finset.mul_sum, mul_left_comm])

private theorem basisSesqForm_apply {n : Type*} [Fintype n] (b : Module.Basis n ℂ V)
    (x y : V) : basisSesqForm b x y = ∑ i, b.repr x i * starRingEnd ℂ (b.repr y i) :=
  rfl

-- A finite-dimensional complex representation of a finite group has an anisotropic
-- `G`-invariant sesquilinear form: the average over `G` of a basis coordinate form.
theorem exists_invariant_sesqForm [Finite G] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) :
    ∃ B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ,
      (∀ x, B x x = 0 → x = 0) ∧ ∀ g x y, B (ρ g x) (ρ g y) = B x y := by
  classical
  have := Fintype.ofFinite G
  let b := Module.finBasis ℂ V
  let B₀ := basisSesqForm b
  refine ⟨∑ g, (B₀.comp (ρ g)).compl₂ (ρ g), fun x hx => ?_, fun h x y => ?_⟩
  · have hsum : ∑ g : G, ∑ i, ((Complex.normSq (b.repr (ρ g x) i) : ℝ) : ℂ) = 0 := by
      simpa [B₀, basisSesqForm_apply, LinearMap.sum_apply, Complex.mul_conj] using hx
    have hreal : ∑ g : G, ∑ i, Complex.normSq (b.repr (ρ g x) i) = 0 := by
      exact_mod_cast hsum
    rw [Finset.sum_eq_zero_iff_of_nonneg fun g _ =>
      Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _] at hreal
    have h1 := hreal 1 (Finset.mem_univ _)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg _] at h1
    refine b.repr.injective (Finsupp.ext fun i => ?_)
    simpa using h1 i (Finset.mem_univ _)
  · simp only [LinearMap.sum_apply, LinearMap.compl₂_apply, LinearMap.comp_apply]
    have hmul : ∀ g : G, ∀ v : V, ρ g (ρ h v) = ρ (g * h) v := fun g v => by
      rw [map_mul, mul_apply_eq_comp]
    simp only [hmul]
    exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => rfl

-- The average over a finite group is self-adjoint for every invariant form.
private theorem isAdjointPair_averageMap {H : Type*} [Group H] [Fintype H]
    [Invertible (Fintype.card H : ℂ)] (σ : Representation ℂ H V)
    (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (hB : ∀ g x y, B (σ g x) (σ g y) = B x y) :
    LinearMap.IsAdjointPair B B σ.averageMap σ.averageMap := by
  have hA : ∀ v, σ.averageMap v = ⅟(Fintype.card H : ℂ) • ∑ g, σ g v := fun v => by
    simp [averageMap, GroupAlgebra.average, map_sum]
  have hinv : ∀ g x y, B (σ g x) y = B x (σ g⁻¹ y) := fun g x y => by
    rw [← hB g x (σ g⁻¹ y), self_inv_apply]
  have hstar : starRingEnd ℂ ⅟(Fintype.card H : ℂ) = ⅟(Fintype.card H : ℂ) := by
    simp [invOf_eq_inv]
  intro x y
  rw [hA, hA, map_smul, map_smulₛₗ, hstar, map_sum, map_sum, LinearMap.smul_apply,
    LinearMap.sum_apply]
  simp only [hinv]
  congr 1
  exact Fintype.sum_equiv (Equiv.inv H) _ _ fun g => rfl

-- For a `G`-invariant form `B`, the average over a finite subgroup `S` is `B`-self-adjoint.
theorem isAdjointPair_averageMap_comp_subtype (ρ : Representation ℂ G V) (S : Subgroup G)
    [Fintype S] (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (hB : ∀ g x y, B (ρ g x) (ρ g y) = B x y) :
    haveI : Invertible (Fintype.card S : ℂ) := invertibleOfNonzero (by simp)
    LinearMap.IsAdjointPair B B (averageMap (ρ.comp S.subtype))
      (averageMap (ρ.comp S.subtype)) :=
  letI : Invertible (Fintype.card S : ℂ) := invertibleOfNonzero (by simp)
  isAdjointPair_averageMap _ B fun g x y => hB g x y

end Representation
