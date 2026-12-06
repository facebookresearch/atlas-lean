/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Referenced conductors in a charge-free linear dielectric -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise

namespace WantedExt.Physics

namespace ReferencedConductor

abbrev Space := EuclideanSpace ℝ (Fin 3)

abbrev Tensor := Matrix (Fin 3) (Fin 3) ℝ

/-- Local `C¹` defining functions are negative inside the domain; their normalized gradients
specify the outward unit normal. -/
def HasC1BoundaryWithNormal (U : Set Space) (ν : Space → Space) : Prop :=
  ∀ x ∈ frontier U, ∃ (W : Set Space) (ρ : Space → ℝ),
    IsOpen W ∧ x ∈ W ∧ ContDiffOn ℝ 1 ρ W ∧ ρ x = 0 ∧ gradient ρ x ≠ 0 ∧
      (∀ y ∈ W, y ∈ U ↔ ρ y < 0) ∧ ν x = ‖gradient ρ x‖⁻¹ • gradient ρ x

/-- `none` refers to infinity; `some G` refers to a grounded enclosure. -/
def IsReference {n : ℕ} (K : Fin n → Set Space) (reference : Option (Set Space)) : Prop :=
  match reference with
  | none => True
  | some G => IsOpen G ∧ Bornology.IsBounded G ∧
      (∃ ν : Space → Space, HasC1BoundaryWithNormal G ν) ∧ ∀ i, K i ⊆ G

def region {n : ℕ} (K : Fin n → Set Space) (reference : Option (Set Space)) : Set Space :=
  (match reference with | none => univ | some G => G) \ ⋃ i, K i

/-- Positive Newtonian capacity in its variational form: the Dirichlet energies of smooth,
compactly supported functions at least one on `K` have a positive lower bound.
The choice of a positive normalization factor does not affect this predicate. -/
def HasPositiveNewtonianCapacity (K : Set Space) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ u : Space → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
    (∀ x ∈ K, 1 ≤ u x) → c ≤ ∫ x, ‖gradient u x‖ ^ 2

def IsPermittivity (Ω : Set Space) (reference : Option (Set Space))
    (ε : Space → Tensor) : Prop :=
  ContDiffOn ℝ 1 ε (closure Ω) ∧
    (∀ x ∈ closure Ω, (ε x).IsSymm) ∧
    (∃ M : ℝ, ∀ x ∈ closure Ω, ‖ε x‖ ≤ M) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ x ∈ closure Ω, ∀ η : Space,
      c * ‖η‖ ^ 2 ≤ inner ℝ η (Matrix.toEuclideanLin (ε x) η)) ∧
    match reference with
    | none => ∃ ε₀ R : ℝ, 0 < ε₀ ∧ 0 < R ∧
        ∀ x ∈ closure Ω, R ≤ ‖x‖ → ε x = ε₀ • (1 : Tensor)
    | some _ => True

/-- Derivatives on the closure are taken within the dielectric region. The coordinate sum is
`div (ε ∇φ)`. The two exterior bounds express the stated big-O decay. -/
def IsAdmissible {n : ℕ} (K : Fin n → Set Space) (reference : Option (Set Space))
    (ε : Space → Tensor) (φ : Space → ℝ) (V : Fin n → ℝ) : Prop :=
  let Ω := region K reference
  let g := gradientWithin φ (closure Ω)
  ContDiffOn ℝ 2 φ Ω ∧ ContDiffOn ℝ 1 φ (closure Ω) ∧
    (∀ x ∈ Ω, (∑ k : Fin 3,
      (fderiv ℝ (fun y => Matrix.toEuclideanLin (ε y) (g y)) x)
        (EuclideanSpace.single k 1) k) = 0) ∧
    (∀ i, ∀ x ∈ frontier (K i), φ x = V i) ∧
    match reference with
    | none => ∃ A B R : ℝ, 0 < A ∧ 0 < B ∧ 0 < R ∧
        ∀ x ∈ Ω, R ≤ ‖x‖ → |φ x| ≤ A / ‖x‖ ∧ ‖g x‖ ≤ B / ‖x‖ ^ 2
    | some G => ∀ x ∈ frontier G, φ x = 0

structure Quantities (n : ℕ) where
  charge : (Space → ℝ) → Fin n → ℝ
  energy : (Space → ℝ) → ℝ
  capacitance : (Fin n → Space → ℝ) → Matrix (Fin n) (Fin n) ℝ

end ReferencedConductor

open ReferencedConductor

/-- A referenced system of `n ≥ 1` pairwise disjoint conductors `Kᵢ = closure (U i)`, where each
`U i` is nonempty, bounded, open, and has `C¹` boundary. Thus every conductor contains a ball
and has positive Newtonian capacity. The reference is either infinity or the boundary of a
bounded open `C¹` enclosure containing all conductors.

The permittivity is `C¹` on the closure of the dielectric region, symmetric, bounded, and
uniformly positive definite; at infinity it equals `ε₀ I`, `ε₀ > 0`, outside a ball.
Admissible real potentials are `C²` in the region and `C¹` on its closure, solve
`div (ε ∇φ) = 0`, and equal the conductor constants `Vᵢ` on their boundaries. They and their
gradients decay respectively as `O(|x|⁻¹)` and `O(|x|⁻²)` at infinity, or vanish on the enclosure.

The charges are `Qᵢ = -∫∂Kᵢ ν · ε ∇φ dS`, with `ν` pointing out of the conductor and
`dS = μHE[2]`, the normalized Euclidean surface measure. These are free surface charges: the
displacement is `D = -ε ∇φ`, and the dielectric has no free charge. The field energy is
`½∫Ω ∇φ · ε ∇φ dV`. For any family of admissible unit-potential solutions, the capacitance
entry `Cᵢⱼ` is the charge on conductor `i` from solution `j`, whose conductor potentials are
`Pi.single j 1`. No existence of such a family is assumed. The reference fixes the additive
constant, so conductor potentials and capacitance are measured against that reference.

Sources: G. Green, *An Essay on the Application of Mathematical Analysis to the Theories of
Electricity and Magnetism* (1828), Articles 4–5, https://arxiv.org/abs/0807.0088v1;
J. C. Maxwell, *A Treatise on Electricity and Magnetism*, Volume 1 (1873), Part I, Chapter III,
Articles 86–87, https://en.wikisource.org/wiki/A_Treatise_on_Electricity_and_Magnetism/Volume_1/Part_1/Chapter_3. -/
public def_wanted referenced_conductor_system (n : ℕ) (hn : 1 ≤ n)
    (U : Fin n → Set Space)
    (hU : ∀ i, IsOpen (U i) ∧ (U i).Nonempty ∧ Bornology.IsBounded (U i))
    (ν : Fin n → Space → Space) (hboundary : ∀ i, HasC1BoundaryWithNormal (U i) (ν i))
    (hdisjoint : Pairwise (fun i j => Disjoint (closure (U i)) (closure (U j))))
    (reference : Option (Set Space))
    (hreference : IsReference (fun i => closure (U i)) reference)
    (ε : Space → Tensor)
    (hε : IsPermittivity (region (fun i => closure (U i)) reference) reference ε) :
    let K := fun i => closure (U i)
    let Ω := region K reference
    {q : Quantities n //
      (∀ i, (∃ a : Space, ∃ r : ℝ, 0 < r ∧ Metric.ball a r ⊆ K i) ∧
        HasPositiveNewtonianCapacity (K i)) ∧
      (∀ (φ : Space → ℝ) (V : Fin n → ℝ), IsAdmissible K reference ε φ V →
        (∀ i, q.charge φ i = -(∫ x in frontier (K i),
          inner ℝ (ν i x) (Matrix.toEuclideanLin (ε x)
            (gradientWithin φ (closure Ω) x)) ∂(Measure.euclideanHausdorffMeasure 2))) ∧
        q.energy φ = (1 / 2 : ℝ) * ∫ x in Ω,
          inner ℝ (gradientWithin φ (closure Ω) x)
            (Matrix.toEuclideanLin (ε x) (gradientWithin φ (closure Ω) x))) ∧
      (∀ φunit : Fin n → Space → ℝ,
        (∀ j, IsAdmissible K reference ε (φunit j) (Pi.single j 1)) →
        ∀ i j, q.capacitance φunit i j = q.charge (φunit j) i) ∧
      (∀ (φ : Space → ℝ) (V : Fin n → ℝ) (a : ℝ),
        IsAdmissible K reference ε φ V →
        IsAdmissible K reference ε (fun x => φ x + a) (fun i => V i + a) → a = 0)}

end WantedExt.Physics
