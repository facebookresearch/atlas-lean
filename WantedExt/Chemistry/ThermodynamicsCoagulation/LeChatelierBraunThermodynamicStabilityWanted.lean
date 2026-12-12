/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # The Le Chatelier–Braun convex-analytic thermodynamic stability theorem -/

@[expose] public section

namespace WantedExt.Chemistry.ThermodynamicsCoagulation

open Matrix Filter Topology

/-- The Hessian matrix `H(x)ᵢⱼ = ∂ᵢ ∂ⱼ Φ(x)` of `Φ : ℝ^ι → ℝ` at `x`, read off from the second
Fréchet derivative on the standard basis vectors. -/
noncomputable def hessianMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (Φ : (ι → ℝ) → ℝ)
    (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => fderiv ℝ (fderiv ℝ Φ) x (Pi.single i 1) (Pi.single j 1)

/-- The vector of conjugate intensities `y = ∇Φ(z)`, with components `yᵢ = ∂ᵢ Φ(z)`. -/
noncomputable def conjugateIntensities {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : (ι → ℝ) → ℝ) (z : ι → ℝ) : ι → ℝ :=
  fun i => fderiv ℝ Φ z (Pi.single i 1)

/-- **The Le Chatelier–Braun theorem (constrained and relaxed responses).** Let `U ⊆ ℝⁿ` be open
with coordinates split as `x = (x₁, x₂)`, `x₁ ∈ ℝᵏ`, `x₂ ∈ ℝ^{n-k}`, `1 ≤ k < n` (the index type is
`Fin k ⊕ Fin m` with `m = n - k ≥ 1`), and let `Φ ∈ C²(U)` have positive definite Hessian
`H(x) = ∇²Φ(x)` at every `x ∈ U` (strict convexity in the chosen variables; for a potential
homogeneous of degree one in all extensive variables one first fixes one extensive variable).
Write `y = ∇Φ(x) = (y₁, y₂)` and `H = [[A, B], [Bᵀ, C]]` with `A` the `k × k` block. Then at every
`x ∈ U`:

1. *constrained response:* the map `x₁ ↦ ∂_{x₁} Φ(x₁, x₂)` at fixed `x₂` has a local inverse near
   `x₁` whose derivative at `∂_{x₁} Φ(x)` is `A⁻¹`, i.e. `(∂x₁/∂y₁)_{x₂} = A⁻¹`;
2. *relaxed response:* the gradient map `z ↦ ∇Φ(z)` has a local inverse near `x` whose derivative
   at `∇Φ(x)` is `H⁻¹`, and the upper-left `k × k` block of `H⁻¹` is
   `(∂x₁/∂y₁)_{y₂} = (A - B C⁻¹ Bᵀ)⁻¹`;
3. in the Loewner order, `0 ≺ A⁻¹ ⪯ (A - B C⁻¹ Bᵀ)⁻¹` and `0 ≺ A - B C⁻¹ Bᵀ ⪯ A`, where `M ⪯ N`
   means `N - M` is positive semidefinite and `0 ≺ M` means `M` is positive definite;
4. equality holds in either inequality if and only if `B = 0`.

Source: P. A. Samuelson, *An extension of the LeChatelier principle*, Econometrica 28 (1960),
no. 2, 368, https://doi.org/10.2307/1907727. -/
public theorem_wanted leChatelierBraun_schur_complement {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (U : Set (Fin k ⊕ Fin m → ℝ)) (hU : IsOpen U) (Φ : (Fin k ⊕ Fin m → ℝ) → ℝ)
    (hΦ : ContDiffOn ℝ 2 Φ U) (hpos : ∀ x ∈ U, (hessianMatrix Φ x).PosDef)
    (x : Fin k ⊕ Fin m → ℝ) (hx : x ∈ U) :
    let H := hessianMatrix Φ x
    let A := H.toBlocks₁₁
    let B := H.toBlocks₁₂
    let C := H.toBlocks₂₂
    let Sc := A - B * C⁻¹ * Bᵀ
    let x₁ : Fin k → ℝ := fun i => x (Sum.inl i)
    let x₂ : Fin m → ℝ := fun j => x (Sum.inr j)
    let F₁ : (Fin k → ℝ) → Fin k → ℝ :=
      fun u i => conjugateIntensities Φ (Sum.elim u x₂) (Sum.inl i)
    (∃ g : (Fin k → ℝ) → Fin k → ℝ, (∀ᶠ u in 𝓝 x₁, g (F₁ u) = u) ∧
      ∃ L : (Fin k → ℝ) →L[ℝ] Fin k → ℝ, HasFDerivAt g L (F₁ x₁) ∧ ∀ v, L v = A⁻¹ *ᵥ v) ∧
    (∃ G : (Fin k ⊕ Fin m → ℝ) → Fin k ⊕ Fin m → ℝ,
      (∀ᶠ z in 𝓝 x, G (conjugateIntensities Φ z) = z) ∧
      ∃ L : (Fin k ⊕ Fin m → ℝ) →L[ℝ] Fin k ⊕ Fin m → ℝ,
        HasFDerivAt G L (conjugateIntensities Φ x) ∧ ∀ v, L v = H⁻¹ *ᵥ v) ∧
    (H⁻¹).toBlocks₁₁ = Sc⁻¹ ∧
    (A⁻¹).PosDef ∧ (Sc⁻¹ - A⁻¹).PosSemidef ∧ Sc.PosDef ∧ (A - Sc).PosSemidef ∧
    (A⁻¹ = Sc⁻¹ ↔ B = 0) ∧ (Sc = A ↔ B = 0)

/-- **The Le Chatelier–Braun theorem, scalar gap (`k = 1`).** In the setting of
`leChatelierBraun_schur_complement` with a single distinguished variable (`k = 1`, index type
`Fin 1 ⊕ Fin m`), write `α = A = H₁₁ > 0` and `s = B C⁻¹ Bᵀ ≥ 0`. Then `0 ≤ s < α`, and the gap
between the relaxed response `(H⁻¹)₁₁ = (∂x₁/∂y₁)_{y₂}` and the constrained response
`α⁻¹ = (∂x₁/∂y₁)_{x₂}` is exactly
`(∂x₁/∂y₁)_{y₂} - (∂x₁/∂y₁)_{x₂} = s / (α (α - s)) ≥ 0`.

Source: P. A. Samuelson, *An extension of the LeChatelier principle*, Econometrica 28 (1960),
no. 2, 368, https://doi.org/10.2307/1907727. -/
public theorem_wanted leChatelierBraun_scalar_gap {m : ℕ} (hm : 1 ≤ m)
    (U : Set (Fin 1 ⊕ Fin m → ℝ)) (hU : IsOpen U) (Φ : (Fin 1 ⊕ Fin m → ℝ) → ℝ)
    (hΦ : ContDiffOn ℝ 2 Φ U) (hpos : ∀ x ∈ U, (hessianMatrix Φ x).PosDef)
    (x : Fin 1 ⊕ Fin m → ℝ) (hx : x ∈ U) :
    let H := hessianMatrix Φ x
    let α := H (Sum.inl 0) (Sum.inl 0)
    let B := H.toBlocks₁₂
    let C := H.toBlocks₂₂
    let s := (B * C⁻¹ * Bᵀ) 0 0
    0 < α ∧ 0 ≤ s ∧ s < α ∧ H⁻¹ (Sum.inl 0) (Sum.inl 0) - α⁻¹ = s / (α * (α - s)) ∧
      0 ≤ s / (α * (α - s))

/-- The indices `{1} ∪ ({2, …, n} \ J)` of the variables left free when `x_j` is held fixed for
`j ∈ J`, for the index type `Fin 1 ⊕ Fin m` (the distinguished variable is `Sum.inl 0`). -/
def freeIndices {m : ℕ} (J : Finset (Fin m)) : Finset (Fin 1 ⊕ Fin m) :=
  {Sum.inl 0} ∪ (Finset.univ \ J).map Function.Embedding.inr

/-- The response `(∂x₁/∂y₁)_J` of the distinguished extensive variable `x₁` to its conjugate
intensity `y₁` when `x_j` is held fixed for `j ∈ J` and `y_j` is held fixed for the remaining
`j ∉ J`. Holding `x_J` fixed restricts the potential to the free variables `{1} ∪ Jᶜ`, whose
Hessian is the principal submatrix of `H` on those indices; holding the remaining intensities fixed
gives the relaxed response of that restriction, the `(1, 1)` entry of the inverse of the
principal submatrix. -/
noncomputable def nestedResponse {m : ℕ} (H : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ)
    (J : Finset (Fin m)) : ℝ :=
  (H.submatrix (fun i : freeIndices J => (i : Fin 1 ⊕ Fin m))
      (fun i : freeIndices J => (i : Fin 1 ⊕ Fin m)))⁻¹
    ⟨Sum.inl 0, Finset.mem_union_left _ (Finset.mem_singleton_self _)⟩
    ⟨Sum.inl 0, Finset.mem_union_left _ (Finset.mem_singleton_self _)⟩

/-- **The Le Chatelier–Samuelson principle (nested constraints).** In the setting of
`leChatelierBraun_scalar_gap` (`k = 1`, positive definite Hessian `H` at `x`), for index sets
`J ⊆ J' ⊆ {2, …, n}` the responses with `x_j` fixed for `j ∈ J` (resp. `J'`) and `y_j` fixed
otherwise satisfy `(∂x₁/∂y₁)_J ≥ (∂x₁/∂y₁)_{J'} > 0`: every additional constraint lowers the
response. The extreme cases are the responses of `leChatelierBraun_schur_complement`:
`J = ∅` gives the relaxed response `(H⁻¹)₁₁` and `J = {2, …, n}` gives the constrained response
`H₁₁⁻¹`.

Source: P. A. Samuelson, *An extension of the LeChatelier principle*, Econometrica 28 (1960),
no. 2, 368, https://doi.org/10.2307/1907727. -/
public theorem_wanted leChatelierSamuelson_nested_constraints {m : ℕ} (hm : 1 ≤ m)
    (U : Set (Fin 1 ⊕ Fin m → ℝ)) (hU : IsOpen U) (Φ : (Fin 1 ⊕ Fin m → ℝ) → ℝ)
    (hΦ : ContDiffOn ℝ 2 Φ U) (hpos : ∀ x ∈ U, (hessianMatrix Φ x).PosDef)
    (x : Fin 1 ⊕ Fin m → ℝ) (hx : x ∈ U) :
    let H := hessianMatrix Φ x
    nestedResponse H ∅ = H⁻¹ (Sum.inl 0) (Sum.inl 0) ∧
    nestedResponse H Finset.univ = (H (Sum.inl 0) (Sum.inl 0))⁻¹ ∧
    ∀ J J' : Finset (Fin m), J ⊆ J' →
      nestedResponse H J' ≤ nestedResponse H J ∧ 0 < nestedResponse H J'

end WantedExt.Chemistry.ThermodynamicsCoagulation
