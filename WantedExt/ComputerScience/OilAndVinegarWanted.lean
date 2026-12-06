/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Module.LinearMap.Polynomial
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

namespace Cslib.Crypto.OilAndVinegar

open MvPolynomial
open scoped ENNReal

noncomputable section

/-- Variables ordered with the vinegar coordinates before the oil coordinates. -/
abbrev Variables (v o : ℕ) := Fin v ⊕ Fin o

/-- The formal homogeneous quadratic polynomial represented by a coefficient matrix. -/
def quadraticPolynomial {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    (M : Matrix ι ι F) : MvPolynomial ι F :=
  ∑ i, X i * M.toMvPolynomial i

/-- An oil-and-vinegar polynomial has only vinegar–vinegar and vinegar–oil terms. -/
def IsOilAndVinegar {F : Type*} [CommSemiring F] {v o : ℕ}
    (f : MvPolynomial (Variables v o) F) : Prop :=
  ∃ (A : Matrix (Fin v) (Fin v) F) (B : Matrix (Fin v) (Fin o) F),
    f = quadraticPolynomial (Matrix.fromBlocks A B 0 0)

/-- The space of central polynomials, with no linear-independence requirement. -/
abbrev CentralPolynomial (F : Type*) [CommSemiring F] (v o : ℕ) :=
  {f : MvPolynomial (Variables v o) F // IsOilAndVinegar f}

/-- Evaluate the `o` central polynomials as a map on the `v + o` coordinates. -/
def centralMap {F : Type*} [CommSemiring F] {v o : ℕ}
    (fs : Fin o → CentralPolynomial F v o) (x : Variables v o → F) : Fin o → F :=
  fun i => eval x (fs i).val

/-- Substitute the invertible linear hiding map into a central polynomial. -/
def publicPolynomial {F : Type*} [Field F] {v o : ℕ}
    (f : CentralPolynomial F v o)
    (T : (Variables v o → F) ≃ₗ[F] (Variables v o → F)) :
    MvPolynomial (Variables v o) F :=
  eval₂Hom C (LinearMap.toMatrix' T.toLinearMap).toMvPolynomial f.val

/-- The public map is the central map composed with the linear hiding map. -/
def publicMap {F : Type*} [Field F] {v o : ℕ}
    (fs : Fin o → CentralPolynomial F v o)
    (T : (Variables v o → F) ≃ₗ[F] (Variables v o → F)) :
    (Variables v o → F) → (Fin o → F) :=
  centralMap fs ∘ T

/-- The coordinate oil subspace is the kernel of the vinegar projection. -/
def oilSubspace (F : Type*) [Field F] (v o : ℕ) : Submodule F (Variables v o → F) :=
  LinearMap.ker (LinearMap.funLeft F F (Sum.inl : Fin v → Variables v o))

/-- The secret oil subspace is the inverse image of the coordinate oil subspace. -/
def secretSubspace {F : Type*} [Field F] {v o : ℕ}
    (T : (Variables v o → F) ≃ₗ[F] (Variables v o → F)) :
    Submodule F (Variables v o → F) :=
  (oilSubspace F v o).comap T.toLinearMap

/-- Version 3.0 represents the secret subspace by the column space of `(O; Iₒ)`. -/
def graphSubspace {F : Type*} [Field F] {v o : ℕ}
    (O : Matrix (Fin v) (Fin o) F) : Submodule F (Variables v o → F) :=
  LinearMap.range (Matrix.fromRows O 1).mulVecLin

/-- The specified degree-four binary modulus. -/
def modulus16 : Polynomial (ZMod 2) :=
  Polynomial.X ^ 4 + Polynomial.X + 1

/-- The specified degree-eight binary modulus. -/
def modulus256 : Polynomial (ZMod 2) :=
  Polynomial.X ^ 8 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X + 1

/-- The quotient presentation of the field with sixteen elements. -/
abbrev Field16 := AdjoinRoot modulus16

/-- The quotient presentation of the field with 256 elements. -/
abbrev Field256 := AdjoinRoot modulus256

/-- **Oil-and-vinegar quadratic maps and the UOV trapdoor.** The central polynomials are
sampled independently, as expressed by the product joint law `hν`; `hτ` gives the uniform
law on invertible linear maps. Independence here is probabilistic, not linear independence.
Every central polynomial is homogeneous quadratic and vanishes on the coordinate oil
subspace. The public polynomials evaluate to the central map composed with `T`, and vanish
on its secret oil subspace of dimension `o`.

In version 3.0 the secret subspace is represented by `(O; Iₒ)`. Every such graph is an
inverse image under an invertible linear map. When `T` has this secret subspace, the public
polynomials admit upper-triangular block representations. For any upper-triangular `P₁`
and any `P₂`, there is a unique upper-triangular `P₃` making the polynomial vanish there.
The two specified binary polynomial quotients are fields of cardinalities 16 and 256.

Source: Ward Beullens et al., *UOV: Unbalanced Oil and Vinegar, Algorithm Specifications
and Supporting Documentation*, Version 3.0, 2026. -/
theorem_wanted uovTrapdoor {F : Type*} [Field F] [Fintype F] (v o : ℕ)
    (μ : Fin o → PMF (CentralPolynomial F v o))
    (ν : PMF (Fin o → CentralPolynomial F v o))
    (hν : ∀ fs, ν fs = ∏ i, μ i (fs i))
    (τ : PMF ((Variables v o → F) ≃ₗ[F] (Variables v o → F)))
    (hτ : ∀ T, τ T =
      (Nat.card ((Variables v o → F) ≃ₗ[F] (Variables v o → F)) : ℝ≥0∞)⁻¹) :
    (∀ i, ν.map (fun fs => fs i) = μ i) ∧
    τ.support = Set.univ ∧
    (∀ (fs : Fin o → CentralPolynomial F v o)
        (T : (Variables v o → F) ≃ₗ[F] (Variables v o → F)),
      (∀ i, (fs i).val.IsHomogeneous 2 ∧ (publicPolynomial (fs i) T).IsHomogeneous 2) ∧
      (∀ x ∈ oilSubspace F v o, centralMap fs x = 0) ∧
      (∀ x i, eval x (publicPolynomial (fs i) T) = publicMap fs T x i) ∧
      (∀ x ∈ secretSubspace T, publicMap fs T x = 0) ∧
      Module.finrank F (secretSubspace T) = o) ∧
    (∀ O : Matrix (Fin v) (Fin o) F,
      Module.finrank F (graphSubspace O) = o ∧
      ∃ T : (Variables v o → F) ≃ₗ[F] (Variables v o → F),
        secretSubspace T = graphSubspace O) ∧
    (∀ (fs : Fin o → CentralPolynomial F v o)
        (T : (Variables v o → F) ≃ₗ[F] (Variables v o → F))
        (O : Matrix (Fin v) (Fin o) F),
      secretSubspace T = graphSubspace O →
      ∃ (P₁ : Fin o → Matrix (Fin v) (Fin v) F)
        (P₂ : Fin o → Matrix (Fin v) (Fin o) F)
        (P₃ : Fin o → Matrix (Fin o) (Fin o) F),
        ∀ i, (P₁ i).IsUpperTriangular ∧ (P₃ i).IsUpperTriangular ∧
          publicPolynomial (fs i) T =
            quadraticPolynomial (Matrix.fromBlocks (P₁ i) (P₂ i) 0 (P₃ i))) ∧
    (∀ (O : Matrix (Fin v) (Fin o) F) (P₁ : Matrix (Fin v) (Fin v) F)
        (P₂ : Matrix (Fin v) (Fin o) F),
      P₁.IsUpperTriangular →
      ∃! P₃ : Matrix (Fin o) (Fin o) F,
        P₃.IsUpperTriangular ∧
        ∀ x ∈ graphSubspace O,
          eval x (quadraticPolynomial (Matrix.fromBlocks P₁ P₂ 0 P₃)) = 0) ∧
    IsField Field16 ∧ Nat.card Field16 = 16 ∧
    IsField Field256 ∧ Nat.card Field256 = 256

end

end Cslib.Crypto.OilAndVinegar

end
