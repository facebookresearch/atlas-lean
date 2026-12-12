/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Block matrices of homomorphisms between finite direct sums of modules

Sending a homomorphism between finite direct sums of modules to its component
maps is a linear isomorphism; block matrices act by the usual formula,
composition is matrix multiplication, and endomorphisms of a repeated summand
form a matrix algebra.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

set_option autoImplicit false

open scoped BigOperators DirectSum

@[expose] public section

namespace MathlibExt.Algebra.BlockMatrixHomDirectSumWanted

/-- **Block matrices of homomorphisms between finite direct sums of modules**: let `A` be a
finite-dimensional unital algebra over a field `F`, and let `M = ⨁ j, M j` and `N = ⨁ i, N i` be
finite direct sums of left `A`-modules of finite dimension over `F` (each summand an `F`-vector
space with `IsScalarTower F A` compatibility). Sending `u : M →ₗ[A] N` to its component maps
`u_{ij} = component_i ∘ u ∘ lof_j` is an `F`-linear isomorphism
`Hom_A(M, N) ≃ₗ[F] Π i j, Hom_A(M_j, N_i)`. A block matrix `U` acts by
`(x_j) ↦ (∑ j, U i j (x_j))_i`; for one decomposition in source and target, the components of a
composite are the matrix product of the components; in particular
`End_A(M₀^{⊕ p}) ≃ₐ[F] Matrix (Fin p) (Fin p) (End_A M₀)` as `F`-algebras.

Source: J. S. Milne, *Group Theory*, version 4.01, Chapter 7, conventions on p. 101 and numbered
observation 7.34, pp. 112–113, equations (31)–(32),
https://www.jmilne.org/math/CourseNotes/GT.pdf. -/
public theorem_wanted homDirectSumBlockMatrix {F A : Type*} [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] {n m : ℕ} (M : Fin n → Type*) (N : Fin m → Type*)
    [∀ j, AddCommGroup (M j)] [∀ j, Module A (M j)] [∀ j, Module F (M j)]
    [∀ j, IsScalarTower F A (M j)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module A (N i)] [∀ i, Module F (N i)]
    [∀ i, IsScalarTower F A (N i)]
    [FiniteDimensional F (⨁ j, M j)] [FiniteDimensional F (⨁ i, N i)] :
    ∃ e : ((⨁ j, M j) →ₗ[A] (⨁ i, N i)) ≃ₗ[F] (Π i j, (M j →ₗ[A] N i)),
      (∀ u i j,
        e u i j = (DirectSum.component A (Fin m) N i).comp
          (u.comp (DirectSum.lof A (Fin n) M j)))
      ∧ (∀ U x i,
        (DirectSum.component A (Fin m) N i) (e.symm U x)
          = ∑ j, U i j ((DirectSum.component A (Fin n) M j) x))
      ∧ (∀ (k : ℕ) (L : Fin k → Type*) [∀ j, AddCommGroup (L j)] [∀ j, Module A (L j)]
          [∀ j, Module F (L j)] [∀ j, IsScalarTower F A (L j)]
          [FiniteDimensional F (⨁ j, L j)]
          (u v : ((⨁ j, L j) →ₗ[A] (⨁ j, L j))) (i l),
          (DirectSum.component A (Fin k) L i).comp
              ((v.comp u).comp (DirectSum.lof A (Fin k) L l))
            = ∑ j, ((DirectSum.component A (Fin k) L i).comp
                (v.comp (DirectSum.lof A (Fin k) L j))).comp
              ((DirectSum.component A (Fin k) L j).comp
                (u.comp (DirectSum.lof A (Fin k) L l))))
      ∧ (∀ (p : ℕ) (M₀ : Type*) [AddCommGroup M₀] [Module A M₀] [Module F M₀]
          [IsScalarTower F A M₀] [FiniteDimensional F M₀],
          Nonempty (Module.End A (⨁ _ : Fin p, M₀) ≃ₐ[F]
            Matrix (Fin p) (Fin p) (Module.End A M₀)))

end MathlibExt.Algebra.BlockMatrixHomDirectSumWanted
