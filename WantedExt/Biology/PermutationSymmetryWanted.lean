/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Control.LinearControllability
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RepresentationTheory.Subrepresentation
public import Mathlib.RingTheory.SimpleModule.Isotypic

/-! # Permutation symmetry obstructs controllability and observability -/

@[expose] public section

namespace WantedExt.Biology.PermutationSymmetryWanted

open MathlibExt.Analysis.Control

/-- The orthogonal node action, with `(P x) i = x (σ⁻¹ i)`. -/
noncomputable def nodePermutation (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ

/-- The natural real representation of a group of node permutations. -/
noncomputable def nodeRepresentation (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) :
    Representation ℝ G (EuclideanSpace ℝ (Fin n)) where
  toFun g := (nodePermutation n g.val).toLinearMap
  map_one' := by
    ext x i
    rfl
  map_mul' g h := by
    ext x i
    simp [nodePermutation, Equiv.piCongrLeft', Equiv.Perm.mul_def]

/-- The nonzero real isotypic components, transported from the group-algebra module. -/
noncomputable def isotypicSpaces (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) :
    Set (Submodule ℝ (EuclideanSpace ℝ (Fin n))) :=
  let ρ := nodeRepresentation n G
  (fun S : Submodule (MonoidAlgebra ℝ G) ρ.asModule =>
    (Subrepresentation.ofSubmodule' (ρ := ρ) S).toSubmodule) ''
      isotypicComponents (MonoidAlgebra ℝ G) ρ.asModule

/-- The states invisible to the first `n` output derivatives, including the output itself. -/
def unobservableSubspace (n q : ℕ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin q)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  ⨅ k : Fin n, LinearMap.ker (C.toLinearMap.comp (A ^ k.val).toLinearMap)

/-- `(A, C)` is observable when its unobservable subspace `unobservableSubspace n q A C`
is zero. -/
def IsObservable (n q : ℕ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin q)) : Prop :=
  unobservableSubspace n q A C = ⊥

/-- For the real system `ẋ = A x + B u`, `y = C x`, a nonidentity node permutation `P`
commuting with `A` obstructs controllability when `P B = B`: the Kalman subspace lies in the
proper fixed space of `P`. It obstructs observability when `C P = C`: the nonzero range of
`P - I` lies in the unobservable subspace. Controllability uses continuous controls on a
positive horizon `T`, as in `isControllableOn_iff_kalman`.

For any group of node permutations commuting with `A`, the nonzero real isotypic components
form an orthogonal direct sum and are `A`-invariant. Such a group is finite because there are
finitely many nodes. An adapted orthonormal basis `α`, partitioned by `block`, gives
`Âᵢⱼ = ⟪α i, A (α j)⟫`, with entries zero between distinct blocks; these are the entries of
`α† A α`. The input rows are `B̂ᵢ u = ⟪α i, B u⟫`, and the output columns are `Ĉᵢ = C (α i)`.
A block with all input rows zero is unreachable, and a block with all output columns zero
is unobservable; either nonzero block prevents the corresponding whole-system property.

Sources: A. J. Whalen, S. N. Brennan, T. D. Sauer and S. J. Schiff, "Observability and
controllability of nonlinear networks: the role of symmetry", Physical Review X 5 (2015),
011005, Sections II and V, Equations (19)–(29), https://doi.org/10.1103/PhysRevX.5.011005;
H. Rubin and H. E. Meadows, "Controllability and observability in linear time-variable
networks with arbitrary symmetry groups", Bell System Technical Journal 51 (1972), 507–542. -/
public theorem_wanted permutationSymmetry_obstructs_controllability_and_observability
    (n p q : ℕ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (T : ℝ) (hT : 0 < T) :
    (∀ σ : Equiv.Perm (Fin n), σ ≠ 1 →
      let P := (nodePermutation n σ).toContinuousLinearMap
      P * A = A * P →
        (P.comp B = B →
          kalmanSubspace A B ≤ Module.End.eigenspace P.toLinearMap 1 ∧
          Module.End.eigenspace P.toLinearMap 1 ≠ ⊤ ∧ ¬ IsControllableOn A B T) ∧
        (C.comp P = C →
          LinearMap.range (P.toLinearMap - LinearMap.id) ≠ ⊥ ∧
          LinearMap.range (P.toLinearMap - LinearMap.id) ≤ unobservableSubspace n q A C ∧
          ¬ IsObservable n q A C)) ∧
    (∀ G : Subgroup (Equiv.Perm (Fin n)),
      (∀ g : G, (nodePermutation n g.val).toContinuousLinearMap * A =
        A * (nodePermutation n g.val).toContinuousLinearMap) →
      ∃ (r : ℕ) (W : Fin r → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
        (α : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
        (block : Fin n → Fin r),
        Set.range W = isotypicSpaces n G ∧ Function.Injective W ∧
        (⨆ j : Fin r, W j) = ⊤ ∧
        Pairwise (fun j k : Fin r => W j ≤ (W k)ᗮ) ∧
        (∀ j : Fin r, W j ≠ ⊥ ∧
          ∀ x : EuclideanSpace ℝ (Fin n), x ∈ W j → A x ∈ W j) ∧
        (∀ j : Fin r, W j = Submodule.span ℝ (α '' {i : Fin n | block i = j})) ∧
        (∀ i j : Fin n, block i ≠ block j → inner ℝ (α i) (A (α j)) = 0) ∧
        (∀ j : Fin r,
          ((∀ i : Fin n, block i = j →
              ∀ u : EuclideanSpace ℝ (Fin p), inner ℝ (α i) (B u) = 0) →
            kalmanSubspace A B ≤ (W j)ᗮ ∧ ¬ IsControllableOn A B T) ∧
          ((∀ i : Fin n, block i = j → C (α i) = 0) →
            W j ≤ unobservableSubspace n q A C ∧ ¬ IsObservable n q A C)))

end WantedExt.Biology.PermutationSymmetryWanted
