/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Homotopy.Path
public import Domains.Chemistry.PotentialEnergySurfaces.PESModels

/-! # Longuet-Higgins sign-change theorem -/

@[expose] public section

open Domains.Chemistry.PotentialEnergySurfaces

namespace WantedExt.Chemistry.PotentialEnergySurfaces

open Matrix

/-- `u` is a normalized real ground eigenvector of the real matrix `A`: `u · u = 1` and
`A u = e u` for an eigenvalue `e` that is at most every root of the characteristic polynomial of
`A` (the lowest eigenvalue). -/
def IsGroundEigenvector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) : Prop :=
  u ⬝ᵥ u = 1 ∧ ∃ e : ℝ, A *ᵥ u = e • u ∧ ∀ μ ∈ A.charpoly.roots, e ≤ μ

/-- The ground-state degeneracy set `D = {R ∈ M | λ₁(R) = λ₂(R)}` of a family `H` of real
symmetric matrices: the points at which the lowest eigenvalue is a root of multiplicity at least
`2` of the characteristic polynomial. -/
def groundDegeneracySet {E : Type*} {n : ℕ} (H : E → Fin n → Fin n → ℝ) (M : Set E) : Set E :=
  {R ∈ M | ∃ e : ℝ, 2 ≤ Polynomial.rootMultiplicity e (Matrix.of (H R)).charpoly ∧
    ∀ μ ∈ (Matrix.of (H R)).charpoly.roots, e ≤ μ}

/-- The loop `γ : [0, 1] → E` has ground-state sign `w ∈ {±1}`: some continuous normalized ground
eigenvector `u(t)` of `H(γ(t))` satisfies `u(1) = w u(0)`. -/
def HasGroundSign {E : Type*} {n : ℕ} (H : E → Fin n → Fin n → ℝ) (γ : unitInterval → E)
    (w : ℤˣ) : Prop :=
  ∃ u : unitInterval → Fin n → ℝ, Continuous u ∧
    (∀ t, IsGroundEigenvector (Matrix.of (H (γ t))) (u t)) ∧ u 1 = ((w : ℤ) : ℝ) • u 0

/-- Part 1 (sign of a loop). Let `M ⊆ ℝ^m` be open and connected, `H : M → 𝒮ₙ` continuous with
values in real symmetric matrices (`n ≥ 2`), and `D` the ground-state degeneracy set. For every
closed loop `γ` in `M \ D`, there is a continuous normalized ground eigenvector along `γ`, and
there is a unique sign `w(γ) ∈ {±1}` such that every continuous normalized ground eigenvector
`u` along `γ` satisfies `u(1) = w(γ) u(0)`.

Sources: Hugh Christopher Longuet-Higgins, *The intersection of potential energy surfaces in
polyatomic molecules*, Proceedings of the Royal Society of London. A 344 (1975) 147–156,
<https://doi.org/10.1098/rspa.1975.0095>. -/
public theorem_wanted groundSign_existsUnique {m n : ℕ} (hn : 2 ≤ n)
    (M : Set (EuclideanSpace ℝ (Fin m))) (hM : IsOpen M) (hMc : IsConnected M)
    (H : EuclideanSpace ℝ (Fin m) → Fin n → Fin n → ℝ) (hH : ContinuousOn H M)
    (hsym : ∀ R ∈ M, ∀ i j, H R i j = H R j i)
    (γ : unitInterval → EuclideanSpace ℝ (Fin m)) (hγ : Continuous γ) (hloop : γ 0 = γ 1)
    (hγM : ∀ t, γ t ∈ M \ groundDegeneracySet H M) :
    (∃ u : unitInterval → Fin n → ℝ, Continuous u ∧
      ∀ t, IsGroundEigenvector (Matrix.of (H (γ t))) (u t)) ∧
    ∃! w : ℤˣ, ∀ u : unitInterval → Fin n → ℝ, Continuous u →
      (∀ t, IsGroundEigenvector (Matrix.of (H (γ t))) (u t)) → u 1 = ((w : ℤ) : ℝ) • u 0

/-- Part 1 (homomorphism and obstruction). In the setting of `groundSign_existsUnique`, the sign
defines a homomorphism `π₁(M \ D) → {±1}` (the first Stiefel–Whitney class of the ground-state
line bundle): it is invariant under homotopy of loops in `M \ D` with fixed base point and
multiplicative under concatenation. In particular, if `w(γ) = -1`, then every continuous map `F`
from the closed unit disc of `ℂ ≅ ℝ²` to `M` whose boundary circle traces `γ`
(`γ(t) = F(exp(2πit))`) meets `D`.

Sources: Hugh Christopher Longuet-Higgins, *The intersection of potential energy surfaces in
polyatomic molecules*, Proceedings of the Royal Society of London. A 344 (1975) 147–156,
<https://doi.org/10.1098/rspa.1975.0095>. -/
public theorem_wanted groundSign_homomorphism {m n : ℕ} (hn : 2 ≤ n)
    (M : Set (EuclideanSpace ℝ (Fin m))) (hM : IsOpen M) (hMc : IsConnected M)
    (H : EuclideanSpace ℝ (Fin m) → Fin n → Fin n → ℝ) (hH : ContinuousOn H M)
    (hsym : ∀ R ∈ M, ∀ i j, H R i j = H R j i) :
    (∀ (x : ↥(M \ groundDegeneracySet H M)) (p q : Path x x), p.Homotopic q → ∀ w : ℤˣ,
      HasGroundSign H (fun t => (p t : EuclideanSpace ℝ (Fin m))) w →
        HasGroundSign H (fun t => (q t : EuclideanSpace ℝ (Fin m))) w) ∧
    (∀ (x : ↥(M \ groundDegeneracySet H M)) (p q : Path x x) (w₁ w₂ : ℤˣ),
      HasGroundSign H (fun t => (p t : EuclideanSpace ℝ (Fin m))) w₁ →
        HasGroundSign H (fun t => (q t : EuclideanSpace ℝ (Fin m))) w₂ →
          HasGroundSign H (fun t => ((p.trans q) t : EuclideanSpace ℝ (Fin m))) (w₁ * w₂)) ∧
    ∀ (γ : unitInterval → EuclideanSpace ℝ (Fin m)) (F : ℂ → EuclideanSpace ℝ (Fin m)),
      ContinuousOn F (Metric.closedBall 0 1) → (∀ z ∈ Metric.closedBall (0 : ℂ) 1, F z ∈ M) →
      (∀ t : unitInterval,
        γ t = F (Complex.exp ((2 * Real.pi * (t : ℝ) : ℝ) * Complex.I))) →
      HasGroundSign H γ (-1) →
        ∃ z ∈ Metric.closedBall (0 : ℂ) 1, F z ∈ groundDegeneracySet H M

/-- Part 2 (counting conical intersections). Let `H` be of class `C¹` on `M`, and `F` a `C¹` map
from the closed unit disc of `ℂ ≅ ℝ²` to `M` whose boundary circle traces the loop `γ`
(`γ(t) = F(exp(2πit))`), such that `F⁻¹(D)` is a finite set `{p₁, …, p_r}` of interior points.
Assume at each `p_j` that `λ₁ = λ₂ < λ₃` (the lowest eigenvalue has multiplicity exactly `2`)
and that the pulled-back family `H ∘ F` is a transverse conical intersection at `p_j` for that
eigenvalue (the splitting forms `ℓ₁, ℓ₂` of `H ∘ F` at `p_j` are linearly independent on `ℝ²`).
Then the ground state changes sign around `γ` by `w(γ) = (-1)^r`.

Sources: Hugh Christopher Longuet-Higgins, *The intersection of potential energy surfaces in
polyatomic molecules*, Proceedings of the Royal Society of London. A 344 (1975) 147–156,
<https://doi.org/10.1098/rspa.1975.0095>. -/
public theorem_wanted groundSign_eq_neg_one_pow_card {m n : ℕ} (hn : 2 ≤ n)
    (M : Set (EuclideanSpace ℝ (Fin m))) (hM : IsOpen M) (hMc : IsConnected M)
    (H : EuclideanSpace ℝ (Fin m) → Fin n → Fin n → ℝ) (hH : ContDiffOn ℝ 1 H M)
    (hsym : ∀ R ∈ M, ∀ i j, H R i j = H R j i)
    (F : ℂ → EuclideanSpace ℝ (Fin m)) (hF : ContDiffOn ℝ 1 F (Metric.closedBall 0 1))
    (hFM : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, F z ∈ M)
    (γ : unitInterval → EuclideanSpace ℝ (Fin m))
    (hγ : ∀ t : unitInterval, γ t = F (Complex.exp ((2 * Real.pi * (t : ℝ) : ℝ) * Complex.I)))
    (pts : Finset ℂ)
    (hpts : {z ∈ Metric.closedBall (0 : ℂ) 1 | F z ∈ groundDegeneracySet H M} = ↑pts)
    (hint : ∀ p ∈ pts, ‖p‖ < 1)
    (hcone : ∀ p ∈ pts, ∃ e : ℝ,
      Polynomial.rootMultiplicity e (Matrix.of (H (F p))).charpoly = 2 ∧
      (∀ μ ∈ (Matrix.of (H (F p))).charpoly.roots, e ≤ μ) ∧
      IsTransverseConicalIntersectionAt (fun z => H (F z)) p e) :
    HasGroundSign H γ ((-1) ^ pts.card)

end WantedExt.Chemistry.PotentialEnergySurfaces
