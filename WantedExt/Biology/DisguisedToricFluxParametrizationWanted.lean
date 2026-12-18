/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.ComplexBalanced
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Tactic

/-! # Flux parametrization of the disguised toric locus -/

@[expose] public section

namespace WantedExt.Biology.DisguisedToricFluxParametrizationWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced
open scoped BigOperators

noncomputable section

/-- A finite simple directed graph with integer exponent vectors as vertices. -/
structure EGraph (n : ℕ) where
  vertices : Finset (Fin n → ℤ)
  edges : Finset ((Fin n → ℤ) × (Fin n → ℤ))
  endpoints : ∀ e ∈ edges, e.1 ∈ vertices ∧ e.2 ∈ vertices
  loopless : ∀ e ∈ edges, e.1 ≠ e.2

abbrev EGraph.Edge {n : ℕ} (G : EGraph n) := {e // e ∈ G.edges}

def Positive {ι : Type*} (x : ι → ℝ) : Prop := ∀ i, 0 < x i

/-- The translation vector `a` of `G`: for each coordinate `i`, the natural number
`a i = ∑_{y ∈ G.vertices} |y i|`. -/
def EGraph.translation {n : ℕ} (G : EGraph n) (i : Fin n) : ℕ :=
  ∑ y ∈ G.vertices, (y i).natAbs

theorem EGraph.translated_nonneg {n : ℕ} (G : EGraph n)
    (y : Fin n → ℤ) (hy : y ∈ G.vertices) (i : Fin n) :
    0 ≤ y i + (G.translation i : ℤ) := by
  have h : (y i).natAbs ≤ G.translation i :=
    Finset.single_le_sum (fun z _ => Nat.zero_le (z i).natAbs) hy
  have h' : ((y i).natAbs : ℤ) ≤ (G.translation i : ℤ) := Int.ofNat_le.mpr h
  have ha : -(y i) ≤ ((y i).natAbs : ℤ) := (neg_le_abs (y i)).trans_eq (Int.abs_eq_natAbs _)
  exact neg_le_iff_add_nonneg'.mp (ha.trans h')

/-- The reaction network on the species `Fin n` whose reactions are the edges `y → y'` of `G`, with
source complex `y + a` and product complex `y' + a` (as natural-number vectors), where
`a = G.translation`. -/
def EGraph.translatedNetwork {n : ℕ} (G : EGraph n) :
    ReactionNetwork (Fin n) G.Edge where
  src e i := (e.1.1 i + (G.translation i : ℤ)).toNat
  prod e i := (e.1.2 i + (G.translation i : ℤ)).toNat

theorem EGraph.translated_src {n : ℕ} (G : EGraph n) (e : G.Edge) (i : Fin n) :
    (G.translatedNetwork.src e i : ℤ) = e.1.1 i + (G.translation i : ℤ) := by
  exact Int.toNat_of_nonneg (G.translated_nonneg _ (G.endpoints _ e.2).1 i)

theorem EGraph.translated_prod {n : ℕ} (G : EGraph n) (e : G.Edge) (i : Fin n) :
    (G.translatedNetwork.prod e i : ℤ) = e.1.2 i + (G.translation i : ℤ) := by
  exact Int.toNat_of_nonneg (G.translated_nonneg _ (G.endpoints _ e.2).2 i)

def EGraph.stoichiometricSubspace {n : ℕ} (G : EGraph n) :
    Submodule ℝ (Fin n → ℝ) := G.translatedNetwork.stoichiometricSubspace

theorem EGraph.reactionVector_eq {n : ℕ} (G : EGraph n) (e : G.Edge) (i : Fin n) :
    (G.translatedNetwork.prod e i : ℝ) - G.translatedNetwork.src e i =
      (e.1.2 i : ℝ) - e.1.1 i := by
  have hs := congrArg (fun z : ℤ => (z : ℝ)) (G.translated_src e i)
  have hp := congrArg (fun z : ℤ => (z : ℝ)) (G.translated_prod e i)
  push_cast at hs hp
  linarith

theorem EGraph.stoichiometricSubspace_eq {n : ℕ} (G : EGraph n) :
    G.stoichiometricSubspace = Submodule.span ℝ
      (Set.range fun e : G.Edge => fun i => (e.1.2 i : ℝ) - e.1.1 i) := by
  have h : (fun e : G.Edge => fun i =>
      (G.translatedNetwork.prod e i : ℝ) - G.translatedNetwork.src e i) =
      (fun e : G.Edge => fun i => (e.1.2 i : ℝ) - e.1.1 i) := by
    funext e i
    exact G.reactionVector_eq e i
  unfold stoichiometricSubspace ReactionNetwork.stoichiometricSubspace
  rw [h]

/-- The mass-action vector field of `G` with rates `κ` at `x`: the product `∏ᵢ xᵢ ^ (−a i)`, where
`a = G.translation`, times the mass-action field of `G.translatedNetwork` with rates `κ` at `x`. -/
def EGraph.massActionField {n : ℕ} (G : EGraph n) (κ : G.Edge → ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  (∏ i, x i ^ (-(G.translation i : ℤ))) • G.translatedNetwork.massActionField κ x

theorem EGraph.massActionField_eq_sum {n : ℕ} (G : EGraph n) (κ : G.Edge → ℝ)
    (x : Fin n → ℝ) (hx : Positive x) (i : Fin n) :
    G.massActionField κ x i =
      ∑ e : G.Edge, κ e * (∏ j, x j ^ (e.1.1 j)) *
        ((e.1.2 i : ℝ) - e.1.1 i) := by
  have hmon : ∀ e : G.Edge,
      (∏ j, x j ^ (-(G.translation j : ℤ))) *
        (∏ j, x j ^ G.translatedNetwork.src e j) = ∏ j, x j ^ (e.1.1 j) := by
    intro e
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [← zpow_natCast, ← zpow_add₀ (hx j).ne', G.translated_src]
    congr 1
    rw [add_comm (e.1.1 j), neg_add_cancel_left]
  simp only [massActionField, Pi.smul_apply, smul_eq_mul,
    ReactionNetwork.massActionField, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [G.reactionVector_eq]
  calc
    _ = κ e * ((∏ j, x j ^ (-(G.translation j : ℤ))) *
        (∏ j, x j ^ G.translatedNetwork.src e j)) *
          ((e.1.2 i : ℝ) - e.1.1 i) := by ring
    _ = _ := by rw [hmon]

/-- For positive rate constants `κ` and a positive `x*` at which `G.translatedNetwork` with rates
`κ` is complex balanced, the positive zeros of `G.massActionField κ` are exactly the positive `x`
with `∑ᵢ (log xᵢ − log x*ᵢ) vᵢ = 0` for every `v` in `G.stoichiometricSubspace`. Derived here from
Horn and Jackson's theorem for the translated network. -/
theorem EGraph.positiveEquilibria_eq {n : ℕ} (G : EGraph n) (κ : G.Edge → ℝ)
    (hκ : Positive κ) (xstar : Fin n → ℝ) (hxstar : Positive xstar)
    (hcb : G.translatedNetwork.IsComplexBalanced κ xstar) :
    {x : Fin n → ℝ | Positive x ∧ G.massActionField κ x = 0} =
      {x | Positive x ∧ ∀ v ∈ G.stoichiometricSubspace,
        (∑ i, (Real.log (x i) - Real.log (xstar i)) * v i) = 0} := by
  have h := G.translatedNetwork.positiveEquilibria_eq hκ hxstar hcb
  ext x
  have hfield (hx : Positive x) :
      G.massActionField κ x = 0 ↔ G.translatedNetwork.massActionField κ x = 0 := by
    have hpos : 0 < ∏ i, x i ^ (-(G.translation i : ℤ)) := by
      apply Finset.prod_pos
      intro i _
      exact zpow_pos (hx i) _
    change (∏ i, x i ^ (-(G.translation i : ℤ))) •
      G.translatedNetwork.massActionField κ x = 0 ↔ _
    rw [smul_eq_zero]
    exact or_iff_right hpos.ne'
  change (Positive x ∧ G.massActionField κ x = 0) ↔ _
  rw [and_congr_right hfield]
  exact Set.ext_iff.mp h x

def EGraph.kineticSubspace {n : ℕ} (G : EGraph n) (κ : G.Edge → ℝ) :
    Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ {v | ∃ x : Fin n → ℝ, Positive x ∧ v = G.massActionField κ x}

/-- For rates `κ` and an integer vector `y`, the sum of `κₑ (y' − y)` over the edges `e = (y → y')`
of `G` with source `y`; it is zero when `y` is the source of no edge. -/
def EGraph.netReactionVector {n : ℕ} (G : EGraph n) (κ : G.Edge → ℝ)
    (y : Fin n → ℤ) : Fin n → ℝ := by
  classical
  exact fun i => ∑ e : G.Edge, if e.1.1 = y then
    κ e * ((e.1.2 i : ℝ) - e.1.1 i) else 0

def DynamicallyEqual {n : ℕ} (G : EGraph n) (κ : G.Edge → ℝ)
    (H : EGraph n) (rates : H.Edge → ℝ) : Prop :=
  ∀ y : Fin n → ℤ, G.netReactionVector κ y = H.netReactionVector rates y

/-- `(G, κ)` is vertex balanced: `G.translatedNetwork` with rates `κ` is complex balanced at some
positive `x`. -/
def EGraph.IsVertexBalanced {n : ℕ} (G : EGraph n) (κ : G.Edge → ℝ) : Prop :=
  ∃ x : Fin n → ℝ, Positive x ∧ G.translatedNetwork.IsComplexBalanced κ x

def EGraph.disguisedToricLocus {n : ℕ} (G : EGraph n) : Set (G.Edge → ℝ) :=
  {κ | Positive κ ∧ ∃ H : EGraph n, ∃ rates : H.Edge → ℝ,
    Positive rates ∧ DynamicallyEqual G κ H rates ∧ H.IsVertexBalanced rates}

/-- Complex balance at concentration one is exactly equality of incoming and outgoing fluxes. -/
def EGraph.IsFluxBalanced {n : ℕ} (G : EGraph n) (β : G.Edge → ℝ) : Prop :=
  G.translatedNetwork.IsComplexBalanced β (fun _ => 1)

def EGraph.disguisedToricFluxCone {n : ℕ} (G : EGraph n) : Set (G.Edge → ℝ) :=
  {β | Positive β ∧ ∃ H : EGraph n, ∃ γ : H.Edge → ℝ,
    Positive γ ∧ DynamicallyEqual G β H γ ∧ H.IsFluxBalanced γ}

def EGraph.positiveClass {n : ℕ} (G : EGraph n) (x₀ : Fin n → ℝ) :
    Set (Fin n → ℝ) := {x | Positive x ∧ x - x₀ ∈ G.stoichiometricSubspace}

/-- `M` is a topological manifold with boundary of dimension `d`: it is Hausdorff and second
countable, and it has an atlas of charts to the closed half-space `EuclideanHalfSpace d` when
`d ≥ 1`, or to the one-point space `EuclideanSpace ℝ (Fin 0)` when `d = 0`. -/
def ManifoldWithBoundary (d : ℕ) (M : Type*) [TopologicalSpace M] : Prop :=
  T2Space M ∧ SecondCountableTopology M ∧
    match d with
    | 0 => Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 0)) M)
    | k + 1 => Nonempty (ChartedSpace (EuclideanHalfSpace (k + 1)) M)

/-- For a finite simple directed E-graph with integer vertices, if its disguised toric locus
is nonempty and its kinetic subspace equals its stoichiometric subspace for every positive
rate vector, then for every positive `x₀` the flux-to-rate map
`(x, β) ↦ (βₑ x⁻ˢʳᶜ⁽ᵉ⁾)ₑ` is a homeomorphism from the positive compatibility class times
the disguised toric flux cone onto the disguised toric locus. The locus is contractible and
a topological manifold with boundary of dimension the sum of the stoichiometric dimension
and the dimension of the linear span of the disguised toric flux cone.

Integer exponents are retained: translating all vertices by `translation` gives the existing
`ReactionNetwork`, and undoing translation multiplies its field and balance equations by the
positive monomial `x⁻ᵃ`. Reaction vectors are unchanged. Strong connectivity is not assumed.

Source: B. Boros, G. Craciun, O. Henriksson and J. Jin, "A flux-based approach for analyzing
the disguised toric locus of reaction networks", Advances in Applied Mathematics 182 (2027),
103160, Theorem 5.3 and Corollary 5.4, https://doi.org/10.1016/j.aam.2026.103160
(arXiv:2510.03621). -/
public theorem_wanted fluxParametrization (n : ℕ) (G : EGraph n)
    (h_nonempty : G.disguisedToricLocus.Nonempty)
    (h_kinetic : ∀ κ : G.Edge → ℝ, Positive κ →
      G.kineticSubspace κ = G.stoichiometricSubspace) :
    (∀ x₀ : Fin n → ℝ, Positive x₀ →
      ∃ Ψ : (G.positiveClass x₀ × G.disguisedToricFluxCone) ≃ₜ G.disguisedToricLocus,
        ∀ (x : G.positiveClass x₀) (β : G.disguisedToricFluxCone) (e : G.Edge),
          (Ψ (x, β)).1 e = β.1 e * ∏ i, x.1 i ^ (-(e.1.1 i))) ∧
    ContractibleSpace G.disguisedToricLocus ∧
    ManifoldWithBoundary
      (Module.finrank ℝ G.stoichiometricSubspace +
        Module.finrank ℝ (Submodule.span ℝ G.disguisedToricFluxCone))
      G.disguisedToricLocus

end

end WantedExt.Biology.DisguisedToricFluxParametrizationWanted
