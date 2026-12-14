/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.LinearAlgebra.Reflection

/-! # Cartan–Dieudonné theorem -/

set_option autoImplicit false

@[expose] public section

namespace WantedExt.LinearAlgebra.CartanDieudonneWanted

universe u v

def IsReflectionProduct {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    [Invertible (2 : K)] (Q : QuadraticForm K V) (φ : V ≃ₗ[K] V) (k : ℕ) : Prop :=
  ∃ (u : Fin k → V) (f : Fin k → Module.Dual K V) (h : ∀ i, f i (u i) = 2),
    (∀ i, Q (u i) ≠ 0) ∧
    (∀ i v, f i v = 2 * QuadraticMap.associated (R := K) Q (u i) v / Q (u i)) ∧
    φ = List.foldl LinearEquiv.trans (LinearEquiv.refl K V)
      (List.ofFn fun i => Module.reflection (h i))

/-- **Cartan–Dieudonné theorem.** Over a field `K` in which `2` is invertible
(i.e. of characteristic different from `2`), every isometry `φ` of a
finite-dimensional nondegenerate quadratic space `(V, Q)` is a product of at most
`n = dim V` hyperplane reflections along anisotropic vectors, with `det φ = (-1)^k`
for a product of `k` reflections. Hence `φ` has determinant `1` if and only if it is
a product of an even number of hyperplane reflections. The bound `k ≤ n` is sharp,
attained by `-id`, which is the product of the `n` reflections along any ordered
orthogonal basis.

Sources: É. Cartan, *Leçons sur la théorie des spineurs*, Hermann, 1938;
J. Dieudonné, *Sur les groupes classiques*, Hermann, 1948;
T. Y. Lam, *Introduction to Quadratic Forms over Fields*, AMS, 2005, Ch. 1,
https://doi.org/10.1090/gsm/067;
W. Scharlau, *Quadratic and Hermitian Forms*, Springer, 1985, Ch. 1,
https://doi.org/10.1007/978-3-642-69971-9. -/
public theorem_wanted cartan_dieudonne {K : Type u} {V : Type v} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Invertible (2 : K)]
    (Q : QuadraticForm K V) (hQ : (QuadraticMap.associated (R := K) Q).SeparatingLeft) :
    (∀ φ : Q.IsometryEquiv Q, ∃ k, k ≤ Module.finrank K V ∧
      IsReflectionProduct Q φ.toLinearEquiv k) ∧
    (∀ φ : Q.IsometryEquiv Q, ∀ k, IsReflectionProduct Q φ.toLinearEquiv k →
      LinearMap.det φ.toLinearEquiv.toLinearMap = (-1) ^ k) ∧
    (∀ φ : Q.IsometryEquiv Q, LinearMap.det φ.toLinearEquiv.toLinearMap = 1 ↔
      ∃ k, Even k ∧ k ≤ 2 * (Module.finrank K V / 2) ∧
        IsReflectionProduct Q φ.toLinearEquiv k) ∧
    ∃ ψ : Q.IsometryEquiv Q, ψ.toLinearEquiv.toLinearMap = -LinearMap.id ∧
      (∀ k, IsReflectionProduct Q ψ.toLinearEquiv k → Module.finrank K V ≤ k) ∧
      ∀ b : Module.Basis (Fin (Module.finrank K V)) K V,
        (∀ i j, i ≠ j → QuadraticMap.associated (R := K) Q (b i) (b j) = 0) →
        ∃ (f : Fin (Module.finrank K V) → Module.Dual K V)
          (h : ∀ i, f i (b i) = 2),
          (∀ i, Q (b i) ≠ 0) ∧
          (∀ i v, f i v =
            2 * QuadraticMap.associated (R := K) Q (b i) v / Q (b i)) ∧
          ψ.toLinearEquiv = List.foldl LinearEquiv.trans (LinearEquiv.refl K V)
            (List.ofFn fun i => Module.reflection (h i))

end WantedExt.LinearAlgebra.CartanDieudonneWanted
