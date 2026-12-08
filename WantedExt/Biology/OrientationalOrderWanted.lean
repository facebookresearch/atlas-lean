/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biochemistry.CoOrientationalOrder
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Orientational and co-orientational order parameters -/

@[expose] public section

namespace WantedExt.Biology.OrientationalOrderWanted

open Domains.Biology.Biochemistry.CoOrientationalOrder
open scoped BigOperators Matrix

/-- For `n ≥ 1` planar fibers with orientation angles `φᵢ` and unit pseudo-vectors
`kᵢ = (cos φᵢ, sin φᵢ)`, the mean order tensor `T = ⟨2 kᵢ kᵢᵀ⟩ - I` has largest
eigenvalue equal to the doubled-angle orientational order formula
`√(⟨cos 2φᵢ⟩² + ⟨sin 2φᵢ⟩²)`, with values in `[0, 1]` and value `1` for aligned
fibers; directors (unit eigenvectors for this eigenvalue) exist, and the parameter
is unchanged when any pseudo-vector changes sign.

For two families with angles `αᵢ` and `βᵢ` at the same sites, the relative field
`fᵢ = (cos θᵢ, sin θᵢ)` with `θᵢ = βᵢ - αᵢ` consists of unit vectors; its largest
tensor eigenvalue is the co-orientational order parameter, with the stated
second-moment closed form and director-projection formula. Independent changes of
sign, swapping the families, and fixed rotations of either family preserve this
parameter; both family directors can be rotated to `(1, 0)` without changing it.
It equals `1` for a family paired with itself and always lies in `[0, 1]`. The
index type `Fin n` with `[NeZero n]` is the source's sites `i = 1, …, n`, and all
constructions are those of `Domains.Biology.Biochemistry.CoOrientationalOrder`.

Source: N. K. Drew, M. A. Eagleson, D. B. Baldo, K. K. Parker and A. Grosberg,
"Metrics for assessing cytoskeletal orientational correlations and consistency",
PLoS Computational Biology 11(4) (2015), e1004190, Theoretical Results, Equations (1)–(8)
and Theorems 1–4; Supplemental Text S1, Equations (2) and (8)–(11),
https://doi.org/10.1371/journal.pcbi.1004190. -/
public theorem_wanted orientational_coorientational_order_parameters
    {n : ℕ} [NeZero n] (φ α β : Fin n → ℝ) :
    IsGreatest (spectrum ℝ (meanOrderTensor fun i ↦ pseudoVector (φ i)))
      (orientationalOrderParameter φ) ∧
    (orientationalOrderParameter φ =
      Real.sqrt ((𝔼 i, Real.cos (2 * φ i)) ^ 2 + (𝔼 i, Real.sin (2 * φ i)) ^ 2)) ∧
    (0 ≤ orientationalOrderParameter φ ∧ orientationalOrderParameter φ ≤ 1) ∧
    ((∃ θ : ℝ, ∀ i, ∃ m : ℤ, φ i = θ + m * Real.pi) →
      orientationalOrderParameter φ = 1) ∧
    (∃ u : Fin 2 → ℝ, u ⬝ᵥ u = 1 ∧
      meanOrderTensor (fun i ↦ pseudoVector (φ i)) *ᵥ u =
        orientationalOrderParameter φ • u) ∧
    (∀ φ' ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) →
      (∀ i, pseudoVector (φ' i) = ε i • pseudoVector (φ i)) →
      orientationalOrderParameter φ' = orientationalOrderParameter φ) ∧
    (∀ i, relativeField α β i ⬝ᵥ relativeField α β i = 1) ∧
    (∀ i, relativeField α β i = ![Real.cos (β i - α i), Real.sin (β i - α i)]) ∧
    IsGreatest (spectrum ℝ (meanOrderTensor (relativeField α β)))
      (coOrientationalOrderParameter α β) ∧
    (coOrientationalOrderParameter α β =
      (𝔼 i, (relativeField α β i 0) ^ 2) +
        (𝔼 i, (relativeField α β i 1) ^ 2) - 1 +
        Real.sqrt (((𝔼 i, (relativeField α β i 0) ^ 2) -
          (𝔼 i, (relativeField α β i 1) ^ 2)) ^ 2 +
          4 * (𝔼 i, relativeField α β i 0 * relativeField α β i 1) ^ 2)) ∧
    (∃ u : Fin 2 → ℝ, u ⬝ᵥ u = 1 ∧
      meanOrderTensor (relativeField α β) *ᵥ u =
        coOrientationalOrderParameter α β • u) ∧
    (∀ u : Fin 2 → ℝ, u ⬝ᵥ u = 1 →
      meanOrderTensor (relativeField α β) *ᵥ u =
        coOrientationalOrderParameter α β • u →
      coOrientationalOrderParameter α β =
        (𝔼 i, 2 * (relativeField α β i ⬝ᵥ u) ^ 2) - 1) ∧
    (∀ α' β' ε δ : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) →
      (∀ i, δ i = 1 ∨ δ i = -1) →
      (∀ i, pseudoVector (α' i) = ε i • pseudoVector (α i)) →
      (∀ i, pseudoVector (β' i) = δ i • pseudoVector (β i)) →
      coOrientationalOrderParameter α' β' = coOrientationalOrderParameter α β) ∧
    coOrientationalOrderParameter β α = coOrientationalOrderParameter α β ∧
    (∀ β' : Fin n → ℝ, ∀ ν : ℝ,
      (∀ i, pseudoVector (β' i) =
        MetaMathlibExt.Matrix.planarRotation ν *ᵥ pseudoVector (β i)) →
      coOrientationalOrderParameter α β' = coOrientationalOrderParameter α β) ∧
    (∀ α' : Fin n → ℝ, ∀ μ : ℝ,
      (∀ i, pseudoVector (α' i) =
        MetaMathlibExt.Matrix.planarRotation μ *ᵥ pseudoVector (α i)) →
      coOrientationalOrderParameter α' β = coOrientationalOrderParameter α β) ∧
    (∃ δ ε : ℝ, (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 0] = 1 ∧
      meanOrderTensor (fun i ↦ pseudoVector (α i + δ)) *ᵥ ![1, 0] =
        orientationalOrderParameter (fun i ↦ α i + δ) • ![1, 0] ∧
      meanOrderTensor (fun i ↦ pseudoVector (β i + ε)) *ᵥ ![1, 0] =
        orientationalOrderParameter (fun i ↦ β i + ε) • ![1, 0] ∧
      coOrientationalOrderParameter (fun i ↦ α i + δ) (fun i ↦ β i + ε) =
        coOrientationalOrderParameter α β) ∧
    coOrientationalOrderParameter α α = 1 ∧
    (0 ≤ coOrientationalOrderParameter α β ∧ coOrientationalOrderParameter α β ≤ 1)

end WantedExt.Biology.OrientationalOrderWanted
