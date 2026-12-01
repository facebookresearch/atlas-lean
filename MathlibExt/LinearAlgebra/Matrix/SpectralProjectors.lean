/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Spectral projectors from an internal sum of generalized eigenspaces

Given an internal direct-sum decomposition into maximal generalized eigenspaces,
its spectral projectors are the components of that decomposition, included back
into the ambient space. This construction does not require an inner product.

## Reference

* Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, revised edition,
  SIAM, 2011, §1.8.2, equations (1.16)–(1.19).
-/

@[expose] public section

namespace MathlibExt.LinearAlgebra.SpectralProjectors

variable {ι K V : Type*} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
variable (f : Module.End K V) (μ : ι → K)
variable (h : DirectSum.IsInternal (fun i ↦ f.maxGenEigenspace (μ i)))

/-- **Spectral projector onto a generalized eigenspace.** Suppose the maximal generalized
eigenspaces of `f` at the scalars `μ i` form an internal direct sum of the whole space `V`.
The projector at `i` sends `x` to its `i`-th component in that sum. The map has values in
`V`, and no choice of an inner product or basis is used. -/
noncomputable def projector (i : ι) : Module.End K V := by
  let E : ι → Submodule K V := fun j ↦ f.maxGenEigenspace (μ j)
  let _ : DirectSum.Decomposition E := h.chooseDecomposition
  exact (E i).subtype.comp
    ((DirectSum.component K ι (fun j ↦ E j) i).comp (DirectSum.decomposeLinearEquiv E).toLinearMap)

/-- A spectral projector always takes values in its own maximal generalized eigenspace. -/
theorem projector_apply_mem (i : ι) (x : V) :
    projector f μ h i x ∈ f.maxGenEigenspace (μ i) := by
  classical
  let E : ι → Submodule K V := fun j ↦ f.maxGenEigenspace (μ j)
  let _ : DirectSum.Decomposition E := h.chooseDecomposition
  exact (DirectSum.decompose E x i).property

/-- The spectral projector at `i` fixes every vector in the `i`-th maximal generalized
 eigenspace of the given internal direct sum. -/
theorem projector_eq_self_of_mem {i : ι} {x : V} (hx : x ∈ f.maxGenEigenspace (μ i)) :
    projector f μ h i x = x := by
  classical
  let E : ι → Submodule K V := fun j ↦ f.maxGenEigenspace (μ j)
  let _ : DirectSum.Decomposition E := h.chooseDecomposition
  exact DirectSum.decompose_of_mem_same E hx

/-- The spectral projector at `i` vanishes on each other summand of the given internal
 direct sum of maximal generalized eigenspaces. -/
theorem projector_eq_zero_of_mem {i j : ι} (hji : j ≠ i) {x : V}
    (hx : x ∈ f.maxGenEigenspace (μ j)) : projector f μ h i x = 0 := by
  classical
  let E : ι → Submodule K V := fun k ↦ f.maxGenEigenspace (μ k)
  let _ : DirectSum.Decomposition E := h.chooseDecomposition
  exact DirectSum.decompose_of_mem_ne E hx hji

/-- The range of each spectral projector is exactly its maximal generalized eigenspace. -/
theorem range_projector (i : ι) :
    LinearMap.range (projector f μ h i) = f.maxGenEigenspace (μ i) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact projector_apply_mem f μ h i y
  · intro hx
    exact ⟨x, projector_eq_self_of_mem f μ h hx⟩

/-- Each spectral projector is idempotent, with multiplication given by composition. -/
theorem projector_mul_self (i : ι) : projector f μ h i * projector f μ h i = projector f μ h i := by
  apply LinearMap.ext
  intro x
  exact projector_eq_self_of_mem f μ h (projector_apply_mem f μ h i x)

/-- Spectral projectors onto distinct summands compose to zero. -/
theorem projector_mul_of_ne {i j : ι} (hij : i ≠ j) :
    projector f μ h i * projector f μ h j = 0 := by
  apply LinearMap.ext
  intro x
  exact projector_eq_zero_of_mem f μ h hij.symm (projector_apply_mem f μ h j x)

/-- For a finite internal direct sum of maximal generalized eigenspaces, the sum of the
 spectral projectors is the identity endomorphism. -/
theorem sum_projector [Fintype ι] : ∑ i, projector f μ h i = 1 := by
  classical
  let E : ι → Submodule K V := fun j ↦ f.maxGenEigenspace (μ j)
  let _ : DirectSum.Decomposition E := h.chooseDecomposition
  apply DirectSum.decompose_lhom_ext E
  intro i
  apply LinearMap.ext
  intro x
  change (∑ j, projector f μ h j) (x : V) = (x : V)
  rw [LinearMap.sum_apply, Finset.sum_eq_single i]
  · exact projector_eq_self_of_mem f μ h x.property
  · intro j _ hji
    exact projector_eq_zero_of_mem f μ h hji.symm x.property
  · simp

/-- An idempotent family with these ranges and pairwise zero products is the spectral
projector family. Once the internal direct sum is given, no separate sum hypothesis is needed. -/
theorem eq_projector_of_range_of_mul (P : ι → Module.End K V)
    (hr : ∀ i, LinearMap.range (P i) = f.maxGenEigenspace (μ i))
    (hi : ∀ i, P i * P i = P i) (hz : ∀ i j, i ≠ j → P i * P j = 0) :
    P = projector f μ h := by
  let E : ι → Submodule K V := fun j ↦ f.maxGenEigenspace (μ j)
  let _ : DirectSum.Decomposition E := h.chooseDecomposition
  funext i
  apply DirectSum.decompose_lhom_ext E
  intro j
  apply LinearMap.ext
  intro x
  change P i (x : V) = projector f μ h i (x : V)
  have hx : (x : V) ∈ LinearMap.range (P j) := by
    rw [hr j]
    exact x.property
  obtain ⟨y, hy⟩ := hx
  by_cases hij : i = j
  · subst j
    rw [projector_eq_self_of_mem f μ h x.property, ← hy]
    exact DFunLike.congr_fun (hi i) y
  · have hji : j ≠ i := fun he ↦ hij he.symm
    rw [projector_eq_zero_of_mem f μ h hji x.property, ← hy]
    exact DFunLike.congr_fun (hz i j hij) y

end MathlibExt.LinearAlgebra.SpectralProjectors
