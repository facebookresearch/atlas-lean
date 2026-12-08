/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import MathlibExt.Analysis.Convex.LinearProgrammingBasic

set_option autoImplicit false

open scoped BigOperators Matrix

namespace MathlibExt.Combinatorics.SimplexDictionaryWanted

/-- A basis is feasible when all of its basic coordinates are nonnegative. -/
public def IsFeasibleBasis {m : ℕ} (bbar : Fin m → ℝ) : Prop :=
  0 ≤ bbar

/-- A basis is nondegenerate when all of its basic coordinates are strictly positive. -/
public def IsNondegenerateBasis {m : ℕ} (bbar : Fin m → ℝ) : Prop :=
  ∀ i : Fin m, 0 < bbar i

/-- A leaving index has a positive pivot coordinate and attains the minimum ratio among
the positive pivot coordinates. -/
public def IsLeavingIndex {m : ℕ} (bbar d : Fin m → ℝ) (i : Fin m) : Prop :=
  0 < d i ∧ ∀ k : Fin m, 0 < d k → bbar i / d i ≤ bbar k / d k

/-- **Simplex dictionary, reduced costs, and pivot step.** The dictionary of a basis for
the standard-form program maximizing `c ⬝ᵥ x` subject to `A *ᵥ x = b` and `0 ≤ x` consists
of the basic coordinates, the basic solution, and the reduced costs, with the defining
conditions below. These are the three components of `data`, respectively.

The embedding `B` enumerates exactly `m` distinct basic columns, and `hB` requires their
square submatrix to be invertible. The nonbasis is the complement of their set. Feasibility
means nonnegative basic coordinates; nondegeneracy means strictly positive basic coordinates.
Every feasible point satisfies the dictionary and objective identities. At a feasible basis,
an entering nonbasic index with positive reduced cost admits a minimum-ratio leaving index
whenever its pivot column has a positive coordinate. Every such leaving index specifies an
invertible exchanged basis and a nonnegative step, which may be zero. Ties are allowed, and
nondegeneracy is not required for a pivot.

Sources: A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986,
Ch. 11, §11.1; V. Chvátal, *Linear Programming*, W. H. Freeman, 1983, Chs. 2–3,
pp. 13–38; D. Bertsimas and J. N. Tsitsiklis, *Introduction to Linear Optimization*,
Athena Scientific, 1997, §§3.2–3.3. -/
public def_wanted simplexDictionary
    (m n : ℕ) (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (hfull : A.rank = m)
    (B : Fin m ↪ Fin n) (hB : IsUnit (A.submatrix id B).det) :
    let basis := Finset.univ.map B
    let nonbasis := basisᶜ
    let N := ↥nonbasis
    let M := A.submatrix id B
    let AN : Matrix (Fin m) N ℝ := A.submatrix id Subtype.val
    let cB : Fin m → ℝ := fun i => c (B i)
    let cN : N → ℝ := fun j => c j
    {data : (Fin m → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) //
      let bbar := data.1
      let xB := data.2.1
      let reduced := data.2.2
      let cbar : N → ℝ := fun j => reduced j
      basis.card = m ∧
        (∀ k : Fin n, k ∈ nonbasis ↔ k ∉ basis) ∧
        bbar = M⁻¹ *ᵥ b ∧
        (∀ i : Fin m, xB (B i) = bbar i) ∧
        (∀ j : N, xB j = 0) ∧
        A *ᵥ xB = b ∧
        MathlibExt.Analysis.Convex.LPBasic.IsBasicPt (Matrix.mulVecLin A) xB ∧
        (0 ≤ xB ↔ IsFeasibleBasis bbar) ∧
        (IsNondegenerateBasis bbar ↔ ∀ i : Fin m, 0 < xB (B i)) ∧
        cbar = cN - ANᵀ *ᵥ ((Mᵀ)⁻¹ *ᵥ cB) ∧
        reduced = c - Aᵀ *ᵥ ((Mᵀ)⁻¹ *ᵥ cB) ∧
        (∀ i : Fin m, reduced (B i) = 0) ∧
        (∀ x : Fin n → ℝ, A *ᵥ x = b → 0 ≤ x →
          let xN : N → ℝ := fun j => x j
          (fun i : Fin m => x (B i)) = bbar - M⁻¹ *ᵥ (AN *ᵥ xN) ∧
            c ⬝ᵥ x = cB ⬝ᵥ bbar + cbar ⬝ᵥ xN) ∧
        (IsFeasibleBasis bbar → ∀ j : N, 0 < cbar j →
          let d := M⁻¹ *ᵥ (fun k : Fin m => A k j)
          (∃ k : Fin m, 0 < d k) →
            (∃ i : Fin m, IsLeavingIndex bbar d i) ∧
            (∀ i : Fin m, IsLeavingIndex bbar d i →
              let θ := bbar i / d i
              0 ≤ θ ∧
                ∃ B' : Fin m ↪ Fin n, B' i = j ∧
                  (∀ k : Fin m, k ≠ i → B' k = B k) ∧
                  Finset.univ.map B' = insert (j : Fin n) (basis.erase (B i)) ∧
                  IsUnit (A.submatrix id B').det))}

end MathlibExt.Combinatorics.SimplexDictionaryWanted
