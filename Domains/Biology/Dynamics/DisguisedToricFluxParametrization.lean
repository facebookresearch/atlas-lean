/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.ComplexBalanced
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

/-!
# Flux parametrization of the disguised toric locus

An E-graph `G` (`EGraph`) is a finite simple directed graph whose vertices are integer vectors.
With rate constants `κ` it defines the mass-action vector field `EGraph.massActionField`,
`f(x) = ∑_{y → y'} κ_{y → y'} x^y (y' - y)`, on the positive orthant; the stoichiometric subspace
`𝒮` is the span of the reaction vectors `y' - y`. Translating every vertex by the vector
`EGraph.translation` turns `G` into an ordinary `ReactionNetwork`
(`EGraph.translatedNetwork`), whose complex balance gives vertex balance. The disguised toric
locus `EGraph.disguisedToricLocus` is the set of positive `κ` for which `(G, κ)` is dynamically
equal to a vertex-balanced `(H, λ)` on some E-graph `H`, and the disguised toric flux cone
`EGraph.disguisedToricFluxCone` is the set of positive fluxes `β` for which `(G, β)` is
dynamically equal to a flux-balanced `(H, γ)`.

## Main result

`fluxParametrization`: if the disguised toric locus of `G` is nonempty and the kinetic subspace
equals the stoichiometric subspace for every positive rate vector, then for every positive `x₀`
the flux-to-rate map `(x, β) ↦ (βₑ x^{-src e})ₑ` is a homeomorphism from the positive
compatibility class of `x₀` times the disguised toric flux cone onto the disguised toric locus,
and the locus is contractible and a topological manifold with boundary of dimension
`dim 𝒮 + dim span 𝓕`, where `𝓕` is the disguised toric flux cone.

## Proof outline

* The inverse map sends `κ` to its equilibrium `x` in the class of `x₀` and to the fluxes
  `κₑ x^{src e}`. The equilibrium exists and is unique by Horn and Jackson's theorem and Birch's
  theorem for a vertex-balanced realization `(H, λ)` of `(G, κ)`
  (`MathlibExt.Biology.Dynamics.ComplexBalanced`); the kinetic-subspace hypothesis makes the
  stoichiometric subspaces of `G` and `H` equal.
* The inverse is continuous by the inverse function theorem for
  `(κ, x) ↦ (κ, f_κ(x) + Q (x - x*))`, where `Q` is a projection with kernel `𝒮`. Its
  derivative is injective: with `w = v / x*` and the vertex-balanced fluxes `γ` of `H`,
  `∑ᵢ wᵢ (Df(x*) v)ᵢ = -(1/2) ∑ₑ γₑ ⟨y'ₑ - yₑ, w⟩²`.
* The flux cone is the closed convex cone of fluxes realizable by nonnegative balanced fluxes on
  pairs of vertices of `G`, cut by the open orthant. A vertex of a realization outside `G` is
  eliminated by rerouting the flux through it, and finitely generated cones are closed by conic
  Carathéodory.
* An open subset of a closed convex set with an interior point is a manifold with boundary:
  charts at interior points, and radial charts built from the gauge at boundary points.

The statement and the outline follow the source (Theorem 5.3 through the implicit function
theorem, Corollary 5.4 through the polyhedral structure of the flux cone, Definitions 2.8, 2.13
and 4.3). The nondegeneracy computation, the elimination of vertices outside `G` (the source
quotes the corresponding reduction to source vertices from Craciun, Jin and Yu), the closedness
of the flux cone and the charts are derived here.

## References

* [B. Boros, G. Craciun, O. Henriksson, J. Jin and D. Rojas La Luz, *A flux-based approach for
  analyzing the disguised toric locus of reaction networks* (Definitions 2.8, 2.13, 4.3,
  Theorem 5.3, Corollary 5.4)][boros2025flux]
-/

@[expose] public section

namespace WantedExt.Biology.DisguisedToricFluxParametrizationWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced
open scoped BigOperators Topology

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

/-! ### Monomials and the translated network -/

/-- The monomial `x ^ y = ∏ᵢ xᵢ ^ yᵢ` with integer exponents. -/
private def mono {n : ℕ} (x : Fin n → ℝ) (y : Fin n → ℤ) : ℝ :=
  ∏ i, x i ^ y i

private theorem mono_pos {n : ℕ} {x : Fin n → ℝ} (hx : Positive x) (y : Fin n → ℤ) :
    0 < mono x y :=
  Finset.prod_pos fun i _ => zpow_pos (hx i) _

private theorem mono_add {n : ℕ} {x : Fin n → ℝ} (hx : Positive x) (y z : Fin n → ℤ) :
    mono x (y + z) = mono x y * mono x z := by
  simp only [mono, Pi.add_apply, zpow_add₀ (hx _).ne', Finset.prod_mul_distrib]

private theorem mono_neg_mul {n : ℕ} {x : Fin n → ℝ} (hx : Positive x) (y : Fin n → ℤ) :
    mono x (-y) * mono x y = 1 := by
  rw [← mono_add hx, neg_add_cancel]
  exact Finset.prod_eq_one fun i _ => by simp

private theorem translate_coe {n : ℕ} (G : EGraph n) {y : Fin n → ℤ} (hy : y ∈ G.vertices)
    (i : Fin n) : ((y i + (G.translation i : ℤ)).toNat : ℤ) = y i + G.translation i :=
  Int.toNat_of_nonneg (G.translated_nonneg y hy i)

private theorem translate_inj {n : ℕ} (G : EGraph n) {y y' : Fin n → ℤ}
    (hy : y ∈ G.vertices) (hy' : y' ∈ G.vertices)
    (h : (fun i => (y i + (G.translation i : ℤ)).toNat) =
      fun i => (y' i + (G.translation i : ℤ)).toNat) : y = y' := by
  funext i
  have h1 := translate_coe G hy i
  have h2 := translate_coe G hy' i
  have h3 := congrFun h i
  rw [h3] at h1
  omega

private theorem src_eq_iff {n : ℕ} (G : EGraph n) (e : G.Edge) {y : Fin n → ℤ}
    (hy : y ∈ G.vertices) :
    G.translatedNetwork.src e = (fun i => (y i + (G.translation i : ℤ)).toNat) ↔ e.1.1 = y := by
  constructor
  · exact fun h => translate_inj G (G.endpoints _ e.2).1 hy h
  · rintro rfl
    rfl

private theorem prod_eq_iff {n : ℕ} (G : EGraph n) (e : G.Edge) {y : Fin n → ℤ}
    (hy : y ∈ G.vertices) :
    G.translatedNetwork.prod e = (fun i => (y i + (G.translation i : ℤ)).toNat) ↔
      e.1.2 = y := by
  constructor
  · exact fun h => translate_inj G (G.endpoints _ e.2).2 hy h
  · rintro rfl
    rfl

/-- Flux balance of `β` on `G`: at every vertex the outgoing flux equals the incoming flux. -/
private theorem isFluxBalanced_iff {n : ℕ} (G : EGraph n) (β : G.Edge → ℝ) :
    G.IsFluxBalanced β ↔ ∀ y : Fin n → ℤ,
      ∑ e ∈ Finset.univ.filter (fun e : G.Edge => e.1.1 = y), β e =
        ∑ e ∈ Finset.univ.filter (fun e : G.Edge => e.1.2 = y), β e := by
  classical
  have hrate : ∀ e, G.translatedNetwork.rate β (fun _ => 1) e = β e := fun e => by
    simp [ReactionNetwork.rate]
  unfold EGraph.IsFluxBalanced ReactionNetwork.IsComplexBalanced
  simp only [hrate]
  constructor
  · intro h y
    by_cases hy : y ∈ G.vertices
    · have h' := h (fun i => (y i + (G.translation i : ℤ)).toNat)
      rw [Finset.filter_congr (fun e _ => src_eq_iff G e hy),
        Finset.filter_congr (fun e _ => prod_eq_iff G e hy)] at h'
      convert h' using 2
    · have h1 : Finset.univ.filter (fun e : G.Edge => e.1.1 = y) = ∅ :=
        Finset.filter_false_of_mem fun e _ he => hy (he ▸ (G.endpoints _ e.2).1)
      have h2 : Finset.univ.filter (fun e : G.Edge => e.1.2 = y) = ∅ :=
        Finset.filter_false_of_mem fun e _ he => hy (he ▸ (G.endpoints _ e.2).2)
      rw [h1, h2]
  · intro h z
    by_cases hz : ∃ y ∈ G.vertices, z = fun i => (y i + (G.translation i : ℤ)).toNat
    · obtain ⟨y, hy, rfl⟩ := hz
      rw [Finset.filter_congr (fun e _ => src_eq_iff G e hy),
        Finset.filter_congr (fun e _ => prod_eq_iff G e hy)]
      convert h y using 2
    · have h1 : Finset.univ.filter (fun e : G.Edge => G.translatedNetwork.src e = z) = ∅ :=
        Finset.filter_false_of_mem fun e _ he =>
          hz ⟨e.1.1, (G.endpoints _ e.2).1, he.symm⟩
      have h2 : Finset.univ.filter (fun e : G.Edge => G.translatedNetwork.prod e = z) = ∅ :=
        Finset.filter_false_of_mem fun e _ he =>
          hz ⟨e.1.2, (G.endpoints _ e.2).2, he.symm⟩
      rw [h1, h2]

/-- Flux balance rewrites a flux-weighted sum of a function of the heads as the same sum over
the tails. -/
private theorem sum_mul_head_eq {n : ℕ} {G : EGraph n} {β : G.Edge → ℝ}
    (h : G.IsFluxBalanced β) (g : (Fin n → ℤ) → ℝ) :
    ∑ e, β e * g e.1.2 = ∑ e, β e * g e.1.1 := by
  classical
  rw [isFluxBalanced_iff] at h
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := G.vertices)
      (g := fun e : G.Edge => e.1.2) (fun e _ => (G.endpoints _ e.2).2),
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := G.vertices)
      (g := fun e : G.Edge => e.1.1) (fun e _ => (G.endpoints _ e.2).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h₁ : ∑ e ∈ Finset.univ.filter (fun e : G.Edge => e.1.2 = y), β e * g e.1.2 =
      ∑ e ∈ Finset.univ.filter (fun e : G.Edge => e.1.2 = y), β e * g y :=
    Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.1 he).2]
  have h₂ : ∑ e ∈ Finset.univ.filter (fun e : G.Edge => e.1.1 = y), β e * g e.1.1 =
      ∑ e ∈ Finset.univ.filter (fun e : G.Edge => e.1.1 = y), β e * g y :=
    Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.1 he).2]
  rw [h₁, h₂, ← Finset.sum_mul, ← Finset.sum_mul, h y]

/-- A flux-balanced flux has zero net reaction vector. -/
private theorem sum_reactionVector_eq_zero {n : ℕ} {G : EGraph n} {β : G.Edge → ℝ}
    (h : G.IsFluxBalanced β) (i : Fin n) :
    ∑ e, β e * ((e.1.2 i : ℝ) - e.1.1 i) = 0 := by
  have := sum_mul_head_eq h (fun y => (y i : ℝ))
  simp only [mul_sub, Finset.sum_sub_distrib, this, sub_self]

/-- The mass-action rate of the translated network at a positive `x`. -/
private theorem rate_eq {n : ℕ} (G : EGraph n) (r : G.Edge → ℝ) {x : Fin n → ℝ}
    (hx : Positive x) (e : G.Edge) :
    G.translatedNetwork.rate r x e = r e * mono x e.1.1 * ∏ i, x i ^ G.translation i := by
  unfold ReactionNetwork.rate mono
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, G.translated_src, zpow_add₀ (hx i).ne', zpow_natCast]

/-- Complex balance of the translated network at a positive `x` is flux balance of the
fluxes `rₑ x^{src e}`. -/
private theorem isComplexBalanced_iff {n : ℕ} (G : EGraph n) (r : G.Edge → ℝ)
    {x : Fin n → ℝ} (hx : Positive x) :
    G.translatedNetwork.IsComplexBalanced r x ↔
      G.IsFluxBalanced (fun e => r e * mono x e.1.1) := by
  have hA : 0 < ∏ i, x i ^ G.translation i := Finset.prod_pos fun i _ => pow_pos (hx i) _
  have h1 : ∀ e, G.translatedNetwork.rate (fun e => r e * mono x e.1.1) (fun _ => 1) e =
      r e * mono x e.1.1 := fun e => by simp [ReactionNetwork.rate]
  unfold EGraph.IsFluxBalanced ReactionNetwork.IsComplexBalanced
  simp only [rate_eq G r hx, h1, ← Finset.sum_mul]
  exact forall_congr' fun z => mul_left_inj' hA.ne'

/-! ### Net reaction vectors and dynamical equality -/

private theorem netReactionVector_apply {n : ℕ} (G : EGraph n) (κ : G.Edge → ℝ)
    (y : Fin n → ℤ) (i : Fin n) :
    G.netReactionVector κ y i =
      ∑ e ∈ Finset.univ.filter (fun e : G.Edge => e.1.1 = y),
        κ e * ((e.1.2 i : ℝ) - e.1.1 i) := by
  classical
  simp only [EGraph.netReactionVector, Finset.sum_filter]

private theorem sum_netReactionVector {n : ℕ} (G : EGraph n) (κ : G.Edge → ℝ)
    (T : Finset (Fin n → ℤ)) (hT : ∀ e : G.Edge, e.1.1 ∈ T) (c : (Fin n → ℤ) → ℝ)
    (i : Fin n) :
    ∑ y ∈ T, c y * G.netReactionVector κ y i =
      ∑ e, κ e * c e.1.1 * ((e.1.2 i : ℝ) - e.1.1 i) := by
  classical
  simp only [netReactionVector_apply, Finset.mul_sum]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun e : G.Edge => {e.1.1})]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_singleton]
    ring
  · intro y e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_singleton]
    constructor
    · rintro ⟨-, rfl⟩
      rfl
    · rintro rfl
      exact ⟨hT e, rfl⟩

private theorem sum_edges_eq {n : ℕ} {G H : EGraph n} {κ : G.Edge → ℝ} {r : H.Edge → ℝ}
    (h : DynamicallyEqual G κ H r) (c : (Fin n → ℤ) → ℝ) (i : Fin n) :
    ∑ e, κ e * c e.1.1 * ((e.1.2 i : ℝ) - e.1.1 i) =
      ∑ e, r e * c e.1.1 * ((e.1.2 i : ℝ) - e.1.1 i) := by
  classical
  rw [← sum_netReactionVector G κ (G.vertices ∪ H.vertices)
      (fun e => Finset.mem_union_left _ (G.endpoints _ e.2).1) c i,
    ← sum_netReactionVector H r (G.vertices ∪ H.vertices)
      (fun e => Finset.mem_union_right _ (H.endpoints _ e.2).1) c i]
  exact Finset.sum_congr rfl fun y _ => by rw [h y]

private theorem massActionField_eq_of_dynamicallyEqual {n : ℕ} {G H : EGraph n}
    {κ : G.Edge → ℝ} {r : H.Edge → ℝ} (h : DynamicallyEqual G κ H r) {x : Fin n → ℝ}
    (hx : Positive x) : G.massActionField κ x = H.massActionField r x := by
  funext i
  rw [G.massActionField_eq_sum κ x hx i, H.massActionField_eq_sum r x hx i]
  exact sum_edges_eq h (fun y => ∏ j, x j ^ y j) i

private theorem netReactionVector_scale {n : ℕ} (G : EGraph n) (κ : G.Edge → ℝ)
    (c : (Fin n → ℤ) → ℝ) (y : Fin n → ℤ) :
    G.netReactionVector (fun e => κ e * c e.1.1) y = c y • G.netReactionVector κ y := by
  funext i
  simp only [netReactionVector_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [(Finset.mem_filter.1 he).2]
  ring

private theorem dynamicallyEqual_scale {n : ℕ} {G H : EGraph n} {κ : G.Edge → ℝ}
    {r : H.Edge → ℝ} (h : DynamicallyEqual G κ H r) (c : (Fin n → ℤ) → ℝ) :
    DynamicallyEqual G (fun e => κ e * c e.1.1) H (fun e => r e * c e.1.1) := fun y => by
  rw [netReactionVector_scale, netReactionVector_scale, h y]

/-! ### Stoichiometric and kinetic subspaces -/

private theorem massActionField_mem {n : ℕ} (G : EGraph n) (κ : G.Edge → ℝ)
    (x : Fin n → ℝ) : G.massActionField κ x ∈ G.stoichiometricSubspace := by
  unfold EGraph.massActionField EGraph.stoichiometricSubspace
  refine Submodule.smul_mem _ _ ?_
  have : G.translatedNetwork.massActionField κ x = ∑ e, (κ e *
      ∏ s, x s ^ G.translatedNetwork.src e s) • (fun s =>
        (G.translatedNetwork.prod e s : ℝ) - G.translatedNetwork.src e s) := by
    funext s
    simp [ReactionNetwork.massActionField, Finset.sum_apply, smul_eq_mul]
  rw [this]
  exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)

/-- In finite dimension a subspace of `Fin n → ℝ` is its own double orthogonal complement
for the dot product. -/
private theorem mem_of_forall_dotProduct_eq_zero {n : ℕ} (W : Submodule ℝ (Fin n → ℝ))
    {w : Fin n → ℝ} (h : ∀ μ : Fin n → ℝ, (∀ v ∈ W, μ ⬝ᵥ v = 0) → w ⬝ᵥ μ = 0) : w ∈ W := by
  let W' : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    W.comap (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
  have hw : WithLp.toLp 2 w ∈ W'ᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [Submodule.mem_orthogonal] at hu
    have hu' : ∀ v ∈ W, WithLp.ofLp u ⬝ᵥ v = 0 := by
      intro v hv
      have := hu (WithLp.toLp 2 v) hv
      rw [EuclideanSpace.inner_eq_star_dotProduct] at this
      simpa [dotProduct_comm] using this
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa using h _ hu'
  rw [Submodule.orthogonal_orthogonal] at hw
  exact hw

private theorem kineticSubspace_le {n : ℕ} {G H : EGraph n} {κ : G.Edge → ℝ}
    {r : H.Edge → ℝ} (h : DynamicallyEqual G κ H r) :
    G.kineticSubspace κ ≤ H.stoichiometricSubspace := by
  unfold EGraph.kineticSubspace
  rw [Submodule.span_le]
  rintro v ⟨x, hx, rfl⟩
  rw [massActionField_eq_of_dynamicallyEqual h hx]
  exact massActionField_mem H r x

/-- For a vertex-balanced realization `(H, r)` of `(G, κ)`, the stoichiometric subspace of
`H` lies in the kinetic subspace of `(G, κ)` (Horn–Jackson). -/
private theorem stoichiometricSubspace_le_kineticSubspace {n : ℕ} {G H : EGraph n}
    {κ : G.Edge → ℝ} {r : H.Edge → ℝ} (h : DynamicallyEqual G κ H r) (hr : Positive r)
    {xH : Fin n → ℝ} (hxH : Positive xH) (hcb : H.translatedNetwork.IsComplexBalanced r xH) :
    H.stoichiometricSubspace ≤ G.kineticSubspace κ := by
  intro v hv
  refine mem_of_forall_dotProduct_eq_zero _ fun μ hμ => ?_
  set c : Fin n → ℝ := fun i => xH i * Real.exp (μ i) with hc_def
  have hc : Positive c := fun i => mul_pos (hxH i) (Real.exp_pos _)
  have hlog : (fun s => Real.log (c s) - Real.log (xH s)) = μ := by
    funext s
    rw [hc_def, Real.log_mul (hxH s).ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have h1 : μ ⬝ᵥ G.massActionField κ c = 0 := hμ _ (Submodule.subset_span ⟨c, hc, rfl⟩)
  rw [massActionField_eq_of_dynamicallyEqual h hc] at h1
  have hpos : 0 < ∏ i, c i ^ (-(H.translation i : ℤ)) :=
    Finset.prod_pos fun i _ => zpow_pos (hc i) _
  have h2 : H.translatedNetwork.helmholtzRate r xH c = 0 := by
    have e1 : H.translatedNetwork.helmholtzRate r xH c =
        μ ⬝ᵥ H.translatedNetwork.massActionField r c := by
      unfold ReactionNetwork.helmholtzRate dotProduct
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [congrFun hlog s]
    rw [e1]
    have : μ ⬝ᵥ H.massActionField r c =
        (∏ i, c i ^ (-(H.translation i : ℤ))) * (μ ⬝ᵥ H.translatedNetwork.massActionField r c) := by
      simp only [EGraph.massActionField, dotProduct_smul, smul_eq_mul]
    rw [this] at h1
    exact (mul_eq_zero.1 h1).resolve_left hpos.ne'
  have hf := (H.translatedNetwork.helmholtzRate_eq_zero_iff hr hxH hcb hc).1 h2
  have hmem : c ∈ {c : Fin n → ℝ | (∀ s, 0 < c s) ∧
      H.translatedNetwork.massActionField r c = 0} := ⟨hc, hf⟩
  rw [H.translatedNetwork.positiveEquilibria_eq hr hxH hcb] at hmem
  have := hmem.2 v hv
  rw [hlog] at this
  rwa [dotProduct_comm]

private theorem stoichiometricSubspace_eq {n : ℕ} {G : EGraph n}
    (hk : ∀ κ : G.Edge → ℝ, Positive κ → G.kineticSubspace κ = G.stoichiometricSubspace)
    {κ : G.Edge → ℝ} (hκ : Positive κ) {H : EGraph n} {r : H.Edge → ℝ}
    (h : DynamicallyEqual G κ H r) (hr : Positive r) {xH : Fin n → ℝ} (hxH : Positive xH)
    (hcb : H.translatedNetwork.IsComplexBalanced r xH) :
    G.stoichiometricSubspace = H.stoichiometricSubspace :=
  le_antisymm ((hk κ hκ).symm.le.trans (kineticSubspace_le h))
    ((stoichiometricSubspace_le_kineticSubspace h hr hxH hcb).trans (hk κ hκ).le)

/-! ### Equilibria in a compatibility class -/

private theorem translatedField_eq_zero {n : ℕ} (G : EGraph n) (κ : G.Edge → ℝ)
    {x : Fin n → ℝ} (hx : Positive x) (h : G.massActionField κ x = 0) :
    G.translatedNetwork.massActionField κ x = 0 := by
  have hpos : 0 < ∏ i, x i ^ (-(G.translation i : ℤ)) :=
    Finset.prod_pos fun i _ => zpow_pos (hx i) _
  exact (smul_eq_zero.1 h).resolve_left hpos.ne'

private theorem eq_of_massActionField_eq_zero {n : ℕ} {G : EGraph n}
    (hk : ∀ κ : G.Edge → ℝ, Positive κ → G.kineticSubspace κ = G.stoichiometricSubspace)
    {κ : G.Edge → ℝ} (hκ : κ ∈ G.disguisedToricLocus) {x x' : Fin n → ℝ}
    (hx : Positive x) (hx' : Positive x') (hxx' : x - x' ∈ G.stoichiometricSubspace)
    (hf : G.massActionField κ x = 0) (hf' : G.massActionField κ x' = 0) : x = x' := by
  obtain ⟨hκpos, H, r, hr, hDE, xH, hxH, hcb⟩ := hκ
  have hS := stoichiometricSubspace_eq hk hκpos hDE hr hxH hcb
  have hE := H.positiveEquilibria_eq r hr xH hxH hcb
  have m1 : x ∈ {x : Fin n → ℝ | Positive x ∧ H.massActionField r x = 0} :=
    ⟨hx, by rw [← massActionField_eq_of_dynamicallyEqual hDE hx]; exact hf⟩
  have m2 : x' ∈ {x : Fin n → ℝ | Positive x ∧ H.massActionField r x = 0} :=
    ⟨hx', by rw [← massActionField_eq_of_dynamicallyEqual hDE hx']; exact hf'⟩
  rw [hE] at m1 m2
  refine eq_of_sub_mem_log_orthogonal (W := G.stoichiometricSubspace) hx hx' hxx' fun v hv => ?_
  rw [hS] at hv
  have h1 := m1.2 v hv
  have h2 := m2.2 v hv
  simp only [dotProduct]
  rw [← sub_eq_zero.2 (h1.trans h2.symm), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem exists_massActionField_eq_zero {n : ℕ} {G : EGraph n}
    (hk : ∀ κ : G.Edge → ℝ, Positive κ → G.kineticSubspace κ = G.stoichiometricSubspace)
    {κ : G.Edge → ℝ} (hκ : κ ∈ G.disguisedToricLocus) {x₀ : Fin n → ℝ} (hx₀ : Positive x₀) :
    ∃ x : Fin n → ℝ, Positive x ∧ x - x₀ ∈ G.stoichiometricSubspace ∧
      G.massActionField κ x = 0 := by
  obtain ⟨hκpos, H, r, hr, hDE, xH, hxH, hcb⟩ := hκ
  have hS := stoichiometricSubspace_eq hk hκpos hDE hr hxH hcb
  obtain ⟨c, hc, hcW, horth⟩ := exists_pos_sub_mem_log_orthogonal G.stoichiometricSubspace hxH hx₀
  refine ⟨c, hc, hcW, ?_⟩
  have hmem : c ∈ {x : Fin n → ℝ | Positive x ∧ H.massActionField r x = 0} := by
    rw [H.positiveEquilibria_eq r hr xH hxH hcb]
    refine ⟨hc, fun v hv => ?_⟩
    rw [← hS] at hv
    simpa [dotProduct] using horth v hv
  rw [massActionField_eq_of_dynamicallyEqual hDE hc]
  exact hmem.2

/-- At a positive equilibrium `x` of a disguised toric `(G, κ)`, the reaction fluxes
`κₑ x^{src e}` lie in the disguised toric flux cone. -/
private theorem flux_mem {n : ℕ} {G : EGraph n} {κ : G.Edge → ℝ}
    (hκ : κ ∈ G.disguisedToricLocus) {x : Fin n → ℝ} (hx : Positive x)
    (hf : G.massActionField κ x = 0) :
    (fun e : G.Edge => κ e * mono x e.1.1) ∈ G.disguisedToricFluxCone := by
  obtain ⟨hκpos, H, r, hr, hDE, xH, hxH, hcb⟩ := hκ
  refine ⟨fun e => mul_pos (hκpos e) (mono_pos hx _), H, fun e => r e * mono x e.1.1,
    fun e => mul_pos (hr e) (mono_pos hx _), dynamicallyEqual_scale hDE _, ?_⟩
  rw [← isComplexBalanced_iff H r hx]
  refine H.translatedNetwork.isComplexBalanced_of_massActionField_eq_zero hr hxH hcb hx ?_
  refine translatedField_eq_zero H r hx ?_
  rw [← massActionField_eq_of_dynamicallyEqual hDE hx]
  exact hf

/-- The rates `βₑ x^{-src e}` of a disguised toric flux `β` have `x` as an equilibrium. -/
private theorem massActionField_rates_eq_zero {n : ℕ} {G : EGraph n} {β : G.Edge → ℝ}
    (hβ : β ∈ G.disguisedToricFluxCone) {x : Fin n → ℝ} (hx : Positive x) :
    G.massActionField (fun e => β e * mono x (-e.1.1)) x = 0 := by
  obtain ⟨-, H, γ, -, hDE, hFB⟩ := hβ
  funext i
  rw [G.massActionField_eq_sum _ x hx i]
  have h1 : ∀ e : G.Edge, β e * mono x (-e.1.1) * (∏ j, x j ^ e.1.1 j) *
      ((e.1.2 i : ℝ) - e.1.1 i) = β e * (fun _ => (1 : ℝ)) e.1.1 *
      ((e.1.2 i : ℝ) - e.1.1 i) := fun e => by
    have := mono_neg_mul hx e.1.1
    simp only [mono] at this ⊢
    rw [mul_assoc (β e), this]
  rw [Finset.sum_congr rfl fun e _ => h1 e, sum_edges_eq hDE (fun _ => 1) i]
  simpa using sum_reactionVector_eq_zero hFB i

/-- The rates `βₑ x^{-src e}` of a disguised toric flux `β` are disguised toric. -/
private theorem rates_mem {n : ℕ} {G : EGraph n} {β : G.Edge → ℝ}
    (hβ : β ∈ G.disguisedToricFluxCone) {x : Fin n → ℝ} (hx : Positive x) :
    (fun e : G.Edge => β e * mono x (-e.1.1)) ∈ G.disguisedToricLocus := by
  obtain ⟨hβpos, H, γ, hγ, hDE, hFB⟩ := hβ
  refine ⟨fun e => mul_pos (hβpos e) (mono_pos hx _), H, fun e => γ e * mono x (-e.1.1),
    fun e => mul_pos (hγ e) (mono_pos hx _), dynamicallyEqual_scale hDE (fun y => mono x (-y)),
    x, hx, ?_⟩
  rw [isComplexBalanced_iff H _ hx]
  convert hFB using 1
  funext e
  rw [mul_assoc, mono_neg_mul hx, mul_one]

/-! ### Continuity of the equilibrium: the implicit function theorem -/

private theorem mono_eq_exp {n : ℕ} {x : Fin n → ℝ} (hx : Positive x) (y : Fin n → ℤ) :
    mono x y = Real.exp (∑ j, (y j : ℝ) * Real.log (x j)) := by
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos (hx j), mul_comm]

private theorem eventually_positive {α : Type*} [TopologicalSpace α] {n : ℕ}
    {g : α → Fin n → ℝ} {a : α} (hg : ContinuousAt g a) (ha : Positive (g a)) :
    ∀ᶠ b in 𝓝 a, Positive (g b) :=
  Filter.eventually_all.2 fun i =>
    ((continuous_apply i).continuousAt.comp hg).tendsto.eventually_const_lt (ha i)

private theorem eventually_positive_line {n : ℕ} {x : Fin n → ℝ} (hx : Positive x)
    (d : Fin n → ℝ) : ∀ᶠ t in 𝓝 (0 : ℝ), Positive (x + t • d) := by
  refine eventually_positive (g := fun t : ℝ => x + t • d) (by fun_prop) ?_
  simpa using hx

private theorem hasDerivAt_mono_line {n : ℕ} {x : Fin n → ℝ} (hx : Positive x)
    (d : Fin n → ℝ) (y : Fin n → ℤ) :
    HasDerivAt (fun t : ℝ => mono (x + t • d) y)
      (mono x y * ∑ j, (y j : ℝ) * (d j / x j)) 0 := by
  have hev : (fun t : ℝ => mono (x + t • d) y) =ᶠ[𝓝 0]
      fun t => Real.exp (∑ j, (y j : ℝ) * Real.log (x j + t * d j)) := by
    filter_upwards [eventually_positive_line hx d] with t ht
    rw [mono_eq_exp ht]
    rfl
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hs : HasDerivAt (fun t : ℝ => ∑ j, (y j : ℝ) * Real.log (x j + t * d j))
      (∑ j, (y j : ℝ) * (d j / x j)) 0 := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hl : HasDerivAt (fun t : ℝ => x j + t * d j) (d j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (d j)).const_add (x j)
    have := (hl.log (by simpa using (hx j).ne')).const_mul (y j : ℝ)
    simpa using this
  have := hs.exp
  rw [mono_eq_exp hx]
  simpa using this

private theorem hasDerivAt_massActionField_line {n : ℕ} (G : EGraph n) (κ : G.Edge → ℝ)
    {x : Fin n → ℝ} (hx : Positive x) (d : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => G.massActionField κ (x + t • d))
      (fun i => ∑ e, κ e * (mono x e.1.1 * ∑ j, (e.1.1 j : ℝ) * (d j / x j)) *
        ((e.1.2 i : ℝ) - e.1.1 i)) 0 := by
  rw [hasDerivAt_pi]
  intro i
  have hev : (fun t : ℝ => G.massActionField κ (x + t • d) i) =ᶠ[𝓝 0]
      fun t => ∑ e, κ e * mono (x + t • d) e.1.1 * ((e.1.2 i : ℝ) - e.1.1 i) := by
    filter_upwards [eventually_positive_line hx d] with t ht
    rw [G.massActionField_eq_sum κ _ ht i]
    rfl
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  exact HasDerivAt.fun_sum fun e _ =>
    ((hasDerivAt_mono_line hx d e.1.1).const_mul (κ e)).mul_const _

private theorem sum_smul_reactionVector_mem {n : ℕ} (G : EGraph n) (a : G.Edge → ℝ) :
    (fun i => ∑ e, a e * ((e.1.2 i : ℝ) - e.1.1 i)) ∈ G.stoichiometricSubspace := by
  rw [EGraph.stoichiometricSubspace_eq]
  have : (fun i => ∑ e, a e * ((e.1.2 i : ℝ) - e.1.1 i)) =
      ∑ e, a e • (fun i => (e.1.2 i : ℝ) - e.1.1 i) := by
    funext i
    simp [Finset.sum_apply, smul_eq_mul]
  rw [this]
  exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)

/-- Nondegeneracy of the equilibrium within its class: the derivative of the vector field at
an equilibrium of a disguised toric `(G, κ)` is injective on the stoichiometric subspace. -/
private theorem eq_zero_of_derivative_eq_zero {n : ℕ} {G : EGraph n}
    (hk : ∀ κ : G.Edge → ℝ, Positive κ → G.kineticSubspace κ = G.stoichiometricSubspace)
    {κ : G.Edge → ℝ} (hκ : κ ∈ G.disguisedToricLocus) {x : Fin n → ℝ} (hx : Positive x)
    (hf : G.massActionField κ x = 0) {d : Fin n → ℝ} (hd : d ∈ G.stoichiometricSubspace)
    (hJ : (fun i => ∑ e, κ e * (mono x e.1.1 * ∑ j, (e.1.1 j : ℝ) * (d j / x j)) *
        ((e.1.2 i : ℝ) - e.1.1 i)) = 0) : d = 0 := by
  obtain ⟨hκpos, H, r, hr, hDE, xH, hxH, hcb⟩ := hκ
  have hS := stoichiometricSubspace_eq hk hκpos hDE hr hxH hcb
  set γ : H.Edge → ℝ := fun e => r e * mono x e.1.1 with hγ_def
  have hγpos : ∀ e, 0 < γ e := fun e => mul_pos (hr e) (mono_pos hx _)
  have hFB : H.IsFluxBalanced γ := by
    rw [← isComplexBalanced_iff H r hx]
    refine H.translatedNetwork.isComplexBalanced_of_massActionField_eq_zero hr hxH hcb hx ?_
    refine translatedField_eq_zero H r hx ?_
    rw [← massActionField_eq_of_dynamicallyEqual hDE hx]
    exact hf
  set w : Fin n → ℝ := fun j => d j / x j with hw_def
  set c : (Fin n → ℤ) → ℝ := fun y => ∑ j, (y j : ℝ) * w j with hc_def
  -- the derivative, transported to `H` by dynamical equality
  have hH : ∀ i, ∑ e, γ e * c e.1.1 * ((e.1.2 i : ℝ) - e.1.1 i) = 0 := by
    intro i
    have h1 := congrFun hJ i
    have h2 := sum_edges_eq hDE (fun y => mono x y * c y) i
    simp only [Pi.zero_apply] at h1
    have h3 : ∑ e, κ e * (mono x e.1.1 * c e.1.1) * ((e.1.2 i : ℝ) - e.1.1 i) = 0 := h1
    rw [h2] at h3
    rw [← h3]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [hγ_def]
    ring
  -- pairing with `w`
  have hpair : ∑ e, γ e * c e.1.1 * (c e.1.2 - c e.1.1) = 0 := by
    have : ∀ e : H.Edge, c e.1.2 - c e.1.1 = ∑ i, ((e.1.2 i : ℝ) - e.1.1 i) * w i := by
      intro e
      simp only [hc_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [this, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h' : ∑ e, γ e * c e.1.1 * (((e.1.2 i : ℝ) - e.1.1 i) * w i) =
        (∑ e, γ e * c e.1.1 * ((e.1.2 i : ℝ) - e.1.1 i)) * w i := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun e _ => by ring
    rw [h', hH i, zero_mul]
  have hsq : ∑ e, γ e * c e.1.2 ^ 2 = ∑ e, γ e * c e.1.1 ^ 2 :=
    sum_mul_head_eq hFB (fun y => c y ^ 2)
  have hzero : ∑ e, γ e * (c e.1.2 - c e.1.1) ^ 2 = 0 := by
    have e1 : ∑ e, γ e * (c e.1.2 - c e.1.1) ^ 2 =
        (∑ e, γ e * c e.1.2 ^ 2 - ∑ e, γ e * c e.1.1 ^ 2) -
          2 * ∑ e, γ e * c e.1.1 * (c e.1.2 - c e.1.1) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by ring
    rw [e1, hsq, hpair]
    ring
  have hedge : ∀ e : H.Edge, c e.1.2 = c e.1.1 := by
    intro e
    have := (Finset.sum_eq_zero_iff_of_nonneg fun e _ =>
      mul_nonneg (hγpos e).le (sq_nonneg _)).1 hzero e (Finset.mem_univ e)
    have := (mul_eq_zero.1 this).resolve_left (hγpos e).ne'
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith
  -- `w` is orthogonal to the stoichiometric subspace
  have horth : ∀ v ∈ G.stoichiometricSubspace, ∑ i, w i * v i = 0 := by
    intro v hv
    rw [hS, EGraph.stoichiometricSubspace_eq] at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨e, rfl⟩ := hv
      have := hedge e
      simp only [hc_def] at this
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => by ring
    | zero => simp
    | add u v _ _ hu hv =>
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hu, hv, add_zero]
    | smul a u _ hu =>
      simp only [Pi.smul_apply, smul_eq_mul]
      have h' : ∑ i, w i * (a * u i) = a * ∑ i, w i * u i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h', hu, mul_zero]
  have hdd := horth d hd
  have hterm : ∀ i ∈ Finset.univ, 0 ≤ w i * d i := fun i _ => by
    simp only [hw_def]
    rw [div_mul_eq_mul_div]
    exact div_nonneg (mul_self_nonneg _) (hx i).le
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hdd i (Finset.mem_univ i)
  simp only [hw_def] at this
  rw [div_mul_eq_mul_div, div_eq_zero_iff] at this
  rcases this with h | h
  · exact mul_self_eq_zero.1 h
  · exact absurd h (hx i).ne'

private theorem contDiffAt_massActionField {n : ℕ} (G : EGraph n) {κ₀ : G.Edge → ℝ}
    {x : Fin n → ℝ} (hx : Positive x) :
    ContDiffAt ℝ ⊤ (fun p : (G.Edge → ℝ) × (Fin n → ℝ) => G.massActionField p.1 p.2)
      (κ₀, x) := by
  have h1 : ContDiffAt ℝ ⊤ (fun p : (G.Edge → ℝ) × (Fin n → ℝ) =>
      ∏ i, p.2 i ^ (-(G.translation i : ℤ))) (κ₀, x) := by
    have : (fun p : (G.Edge → ℝ) × (Fin n → ℝ) => ∏ i, p.2 i ^ (-(G.translation i : ℤ))) =
        fun p => ∏ i, (p.2 i ^ G.translation i)⁻¹ := by
      funext p
      exact Finset.prod_congr rfl fun i _ => by rw [zpow_neg, zpow_natCast]
    rw [this]
    refine contDiffAt_prod fun i _ => ?_
    exact ContDiffAt.inv (by fun_prop) (pow_ne_zero _ (hx i).ne')
  have h2 : ContDiffAt ℝ ⊤ (fun p : (G.Edge → ℝ) × (Fin n → ℝ) =>
      G.translatedNetwork.massActionField p.1 p.2) (κ₀, x) := by
    unfold ReactionNetwork.massActionField
    rw [contDiffAt_pi]
    intro s
    fun_prop
  exact h1.smul h2

/-- Implicit function theorem for the equilibria: near a disguised toric `κ₀` with a positive
equilibrium `x`, a continuous choice of positive equilibria in the class of `x`. -/
private theorem exists_local_equilibrium {n : ℕ} {G : EGraph n}
    (hk : ∀ κ : G.Edge → ℝ, Positive κ → G.kineticSubspace κ = G.stoichiometricSubspace)
    {κ₀ : G.Edge → ℝ} (hκ₀ : κ₀ ∈ G.disguisedToricLocus) {x : Fin n → ℝ} (hx : Positive x)
    (hf : G.massActionField κ₀ x = 0) :
    ∃ g : (G.Edge → ℝ) → (Fin n → ℝ), ContinuousAt g κ₀ ∧ g κ₀ = x ∧
      ∀ᶠ κ in 𝓝 κ₀, Positive (g κ) ∧ G.massActionField κ (g κ) = 0 ∧
        g κ - x ∈ G.stoichiometricSubspace := by
  classical
  obtain ⟨S', hSS'⟩ := G.stoichiometricSubspace.exists_isCompl
  set Q : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := S'.projection G.stoichiometricSubspace hSS'.symm
    with hQ_def
  have hQmem : ∀ v, Q v ∈ S' := fun v => Submodule.projection_apply_mem _ _
  have hQzero : ∀ {v}, Q v = 0 → v ∈ G.stoichiometricSubspace := fun h =>
    (Submodule.projection_apply_eq_zero_iff _).1 h
  have hsplit : ∀ {a b : Fin n → ℝ}, a ∈ G.stoichiometricSubspace → b ∈ S' → a + b = 0 →
      a = 0 ∧ b = 0 := by
    intro a b ha hb hab
    have hb' : b = -a := eq_neg_of_add_eq_zero_right hab
    have h0 : a = 0 := (Submodule.disjoint_def.1 hSS'.disjoint) a ha
      (by rw [← neg_neg a, ← hb']; exact S'.neg_mem hb)
    exact ⟨h0, by rw [hb', h0, neg_zero]⟩
  set Φ : (G.Edge → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) :=
    fun p => G.massActionField p.1 p.2 + Q (p.2 - x) with hΦ_def
  set F : (G.Edge → ℝ) × (Fin n → ℝ) → (G.Edge → ℝ) × (Fin n → ℝ) :=
    fun p => (p.1, Φ p) with hF_def
  set p₀ : (G.Edge → ℝ) × (Fin n → ℝ) := (κ₀, x) with hp₀_def
  have hΦcd : ContDiffAt ℝ ⊤ Φ p₀ := by
    refine (contDiffAt_massActionField G hx).add ?_
    have : ContDiff ℝ ⊤ fun p : (G.Edge → ℝ) × (Fin n → ℝ) => Q (p.2 - x) :=
      (Q.toContinuousLinearMap.contDiff).comp (contDiff_snd.sub contDiff_const)
    exact this.contDiffAt
  have hFcd : ContDiffAt ℝ ⊤ F p₀ := contDiffAt_fst.prodMk hΦcd
  have hΦd : HasFDerivAt Φ (fderiv ℝ Φ p₀) p₀ :=
    (hΦcd.differentiableAt (by simp)).hasFDerivAt
  have hFd : HasFDerivAt F ((ContinuousLinearMap.fst ℝ _ _).prod (fderiv ℝ Φ p₀)) p₀ :=
    hasFDerivAt_fst.prodMk hΦd
  set D := (ContinuousLinearMap.fst ℝ (G.Edge → ℝ) (Fin n → ℝ)).prod (fderiv ℝ Φ p₀) with hD_def
  -- the derivative is injective
  have hinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
    have hv1 : v.1 = 0 := congrArg Prod.fst hv
    have hv2 : fderiv ℝ Φ p₀ v = 0 := congrArg Prod.snd hv
    obtain ⟨dκ, d⟩ := v
    simp only at hv1
    subst hv1
    -- derivative of `Φ` along the line `t ↦ (κ₀, x + t • d)`
    have hline : HasDerivAt (fun t : ℝ => p₀ + t • ((0 : G.Edge → ℝ), d)) ((0 : G.Edge → ℝ), d)
        0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : G.Edge → ℝ), d)).const_add p₀
    have h1 := HasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hΦd hline (by simp [hp₀_def])
    have h2 : HasDerivAt (fun t : ℝ => Φ (p₀ + t • ((0 : G.Edge → ℝ), d)))
        ((fun i => ∑ e, κ₀ e * (mono x e.1.1 * ∑ j, (e.1.1 j : ℝ) * (d j / x j)) *
          ((e.1.2 i : ℝ) - e.1.1 i)) + Q d) 0 := by
      have hQd : HasDerivAt (fun t : ℝ => Q (t • d)) (Q d) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Q d))
      have := (hasDerivAt_massActionField_line G κ₀ hx d).add hQd
      convert this using 2 with t
      simp [hΦ_def, hp₀_def, Prod.smul_mk]
    have heq := h1.unique h2
    rw [hv2] at heq
    obtain ⟨hJ, hQd⟩ := hsplit (sum_smul_reactionVector_mem G _) (hQmem d) heq.symm
    have hd : d = 0 := eq_zero_of_derivative_eq_zero hk hκ₀ hx hf (hQzero hQd) hJ
    simp [hd]
  have hsurj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hinj
  set e : ((G.Edge → ℝ) × (Fin n → ℝ)) ≃L[ℝ] ((G.Edge → ℝ) × (Fin n → ℝ)) :=
    (LinearEquiv.ofBijective D.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv with he_def
  have he : (e : ((G.Edge → ℝ) × (Fin n → ℝ)) →L[ℝ] ((G.Edge → ℝ) × (Fin n → ℝ))) = D := by
    ext v <;> rfl
  have hstrict : HasStrictFDerivAt F
      (e : ((G.Edge → ℝ) × (Fin n → ℝ)) →L[ℝ] ((G.Edge → ℝ) × (Fin n → ℝ))) p₀ := by
    rw [he]
    exact hFcd.hasStrictFDerivAt hFd (by simp)
  have hFp₀ : F p₀ = (κ₀, 0) := by
    simp [hF_def, hΦ_def, hp₀_def, hf]
  set L := hstrict.localInverse F e p₀ with hL_def
  have hcont : Continuous fun κ : G.Edge → ℝ => ((κ, 0) : (G.Edge → ℝ) × (Fin n → ℝ)) := by
    fun_prop
  have hLc : ContinuousAt (fun κ : G.Edge → ℝ => L (κ, 0)) κ₀ := by
    have := hstrict.localInverse_continuousAt
    rw [hFp₀] at this
    exact ContinuousAt.comp (f := fun κ : G.Edge → ℝ => ((κ, 0) : (G.Edge → ℝ) × (Fin n → ℝ)))
      (x := κ₀) this hcont.continuousAt
  refine ⟨fun κ => (L (κ, 0)).2, continuous_snd.continuousAt.comp hLc, ?_, ?_⟩
  · change (L (κ₀, 0)).2 = x
    rw [← hFp₀, hL_def, hstrict.localInverse_apply_image]
  · have hev1 : ∀ᶠ κ in 𝓝 κ₀, F (L (κ, 0)) = (κ, 0) := by
      have := hstrict.eventually_right_inverse
      rw [hFp₀] at this
      exact hcont.continuousAt.tendsto.eventually this
    have hx' : Positive (L (κ₀, 0)).2 := by
      rw [← hFp₀, hL_def, hstrict.localInverse_apply_image]
      exact hx
    have hev2 := eventually_positive (continuous_snd.continuousAt.comp hLc) hx'
    filter_upwards [hev1, hev2] with κ h1 h2
    have hq1 : (L (κ, 0)).1 = κ := congrArg Prod.fst h1
    have hq2 : Φ (L (κ, 0)) = 0 := congrArg Prod.snd h1
    simp only [hΦ_def, hq1] at hq2
    obtain ⟨h0, hQ0⟩ := hsplit (massActionField_mem G κ _) (hQmem _) hq2
    exact ⟨h2, h0, hQzero hQ0⟩

/-! ### The flux-to-rate homeomorphism -/

private theorem exists_eqPoint {n : ℕ} {G : EGraph n}
    (hk : ∀ κ : G.Edge → ℝ, Positive κ → G.kineticSubspace κ = G.stoichiometricSubspace)
    {x₀ : Fin n → ℝ} (hx₀ : Positive x₀) (κ : G.disguisedToricLocus) :
    ∃ x : Fin n → ℝ, Positive x ∧ x - x₀ ∈ G.stoichiometricSubspace ∧
      G.massActionField κ.1 x = 0 :=
  exists_massActionField_eq_zero hk κ.2 hx₀

/-- The equilibrium of `(G, κ)` in the positive compatibility class of `x₀`. -/
private def eqPoint {n : ℕ} {G : EGraph n}
    (hk : ∀ κ : G.Edge → ℝ, Positive κ → G.kineticSubspace κ = G.stoichiometricSubspace)
    {x₀ : Fin n → ℝ} (hx₀ : Positive x₀) (κ : G.disguisedToricLocus) : Fin n → ℝ :=
  Classical.choose (exists_eqPoint hk hx₀ κ)

private theorem eqPoint_spec {n : ℕ} {G : EGraph n}
    (hk : ∀ κ : G.Edge → ℝ, Positive κ → G.kineticSubspace κ = G.stoichiometricSubspace)
    {x₀ : Fin n → ℝ} (hx₀ : Positive x₀) (κ : G.disguisedToricLocus) :
    Positive (eqPoint hk hx₀ κ) ∧ eqPoint hk hx₀ κ - x₀ ∈ G.stoichiometricSubspace ∧
      G.massActionField κ.1 (eqPoint hk hx₀ κ) = 0 :=
  Classical.choose_spec (exists_eqPoint hk hx₀ κ)

private theorem continuous_eqPoint {n : ℕ} {G : EGraph n}
    (hk : ∀ κ : G.Edge → ℝ, Positive κ → G.kineticSubspace κ = G.stoichiometricSubspace)
    {x₀ : Fin n → ℝ} (hx₀ : Positive x₀) : Continuous (eqPoint hk hx₀) := by
  rw [continuous_iff_continuousAt]
  intro κ₀
  obtain ⟨hpos, hmem, hf⟩ := eqPoint_spec hk hx₀ κ₀
  obtain ⟨g, hgc, -, hev⟩ := exists_local_equilibrium hk κ₀.2 hpos hf
  have hev' : ∀ᶠ κ in 𝓝 κ₀, g κ.1 = eqPoint hk hx₀ κ := by
    have := (continuous_subtype_val.continuousAt (x := κ₀)).tendsto.eventually hev
    filter_upwards [this] with κ ⟨h1, h2, h3⟩
    obtain ⟨q1, q2, q3⟩ := eqPoint_spec hk hx₀ κ
    refine eq_of_massActionField_eq_zero hk κ.2 h1 q1 ?_ h2 q3
    have := G.stoichiometricSubspace.sub_mem (G.stoichiometricSubspace.add_mem h3 hmem) q2
    convert this using 1
    abel
  exact (hgc.comp continuous_subtype_val.continuousAt).congr hev'

private theorem continuous_mono_comp {α : Type*} [TopologicalSpace α] {n : ℕ}
    {f : α → Fin n → ℝ} (hf : Continuous f) (hpos : ∀ a, Positive (f a)) (y : Fin n → ℤ) :
    Continuous fun a => mono (f a) y := by
  unfold mono
  refine continuous_finsetProd _ fun i _ => ?_
  exact ((continuous_apply i).comp hf).zpow₀ _ fun a => Or.inl (hpos a i).ne'

/-- The flux-to-rate map `(x, β) ↦ (βₑ x^{-src e})ₑ` as an equivalence. -/
private def fluxRateEquiv {n : ℕ} {G : EGraph n}
    (hk : ∀ κ : G.Edge → ℝ, Positive κ → G.kineticSubspace κ = G.stoichiometricSubspace)
    {x₀ : Fin n → ℝ} (hx₀ : Positive x₀) :
    (G.positiveClass x₀ × G.disguisedToricFluxCone) ≃ G.disguisedToricLocus where
  toFun p := ⟨fun e => p.2.1 e * mono p.1.1 (-e.1.1), rates_mem p.2.2 p.1.2.1⟩
  invFun κ := (⟨eqPoint hk hx₀ κ, (eqPoint_spec hk hx₀ κ).1, (eqPoint_spec hk hx₀ κ).2.1⟩,
    ⟨fun e => κ.1 e * mono (eqPoint hk hx₀ κ) e.1.1,
      flux_mem κ.2 (eqPoint_spec hk hx₀ κ).1 (eqPoint_spec hk hx₀ κ).2.2⟩)
  left_inv p := by
    obtain ⟨⟨x, hx, hxS⟩, ⟨β, hβ⟩⟩ := p
    set κ : G.disguisedToricLocus := ⟨fun e => β e * mono x (-e.1.1), rates_mem hβ hx⟩
    have heq : eqPoint hk hx₀ κ = x := by
      obtain ⟨q1, q2, q3⟩ := eqPoint_spec hk hx₀ κ
      refine eq_of_massActionField_eq_zero hk κ.2 q1 hx ?_ q3
        (massActionField_rates_eq_zero hβ hx)
      have := G.stoichiometricSubspace.sub_mem q2 hxS
      convert this using 1
      abel
    refine Prod.ext (Subtype.ext heq) (Subtype.ext (funext fun e => ?_))
    change β e * mono x (-e.1.1) * mono (eqPoint hk hx₀ κ) e.1.1 = β e
    rw [heq, mul_assoc, mono_neg_mul hx, mul_one]
  right_inv κ := by
    refine Subtype.ext (funext fun e => ?_)
    change κ.1 e * mono (eqPoint hk hx₀ κ) e.1.1 * mono (eqPoint hk hx₀ κ) (-e.1.1) = κ.1 e
    rw [mul_assoc, mul_comm (mono _ e.1.1), mono_neg_mul (eqPoint_spec hk hx₀ κ).1, mul_one]

/-- The flux-to-rate map as a homeomorphism. -/
private def fluxRateHomeomorph {n : ℕ} {G : EGraph n}
    (hk : ∀ κ : G.Edge → ℝ, Positive κ → G.kineticSubspace κ = G.stoichiometricSubspace)
    {x₀ : Fin n → ℝ} (hx₀ : Positive x₀) :
    (G.positiveClass x₀ × G.disguisedToricFluxCone) ≃ₜ G.disguisedToricLocus where
  toEquiv := fluxRateEquiv hk hx₀
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun e => ?_) _
    exact ((continuous_apply e).comp (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_mono_comp (continuous_subtype_val.comp continuous_fst)
        (fun p => p.1.2.1) _)
  continuous_invFun := by
    have hc := continuous_eqPoint hk hx₀
    refine Continuous.prodMk (hc.subtype_mk _) (Continuous.subtype_mk ?_ _)
    exact continuous_pi fun e => ((continuous_apply e).comp continuous_subtype_val).mul
      (continuous_mono_comp hc (fun κ => (eqPoint_spec hk hx₀ κ).1) _)

private theorem fluxRateHomeomorph_apply {n : ℕ} {G : EGraph n}
    (hk : ∀ κ : G.Edge → ℝ, Positive κ → G.kineticSubspace κ = G.stoichiometricSubspace)
    {x₀ : Fin n → ℝ} (hx₀ : Positive x₀) (x : G.positiveClass x₀)
    (β : G.disguisedToricFluxCone) (e : G.Edge) :
    (fluxRateHomeomorph hk hx₀ (x, β)).1 e = β.1 e * ∏ i, x.1 i ^ (-(e.1.1 i)) :=
  rfl

/-! ### The disguised toric flux cone is a closed convex cone cut by the open orthant -/

private theorem netReactionVector_add {n : ℕ} (G : EGraph n) (β₁ β₂ : G.Edge → ℝ)
    (y : Fin n → ℤ) :
    G.netReactionVector (β₁ + β₂) y = G.netReactionVector β₁ y + G.netReactionVector β₂ y := by
  funext i
  simp only [netReactionVector_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem netReactionVector_smul {n : ℕ} (G : EGraph n) (a : ℝ) (β : G.Edge → ℝ)
    (y : Fin n → ℤ) : G.netReactionVector (a • β) y = a • G.netReactionVector β y := by
  funext i
  simp only [netReactionVector_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem netReactionVector_eq_zero {n : ℕ} (G : EGraph n) (β : G.Edge → ℝ)
    {y : Fin n → ℤ} (hy : y ∉ G.vertices) : G.netReactionVector β y = 0 := by
  funext i
  rw [netReactionVector_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun e he => ?_
  exact absurd ((Finset.mem_filter.1 he).2 ▸ (G.endpoints _ e.2).1) hy

/-- Nonnegative fluxes `c` on ordered pairs of vertices of `G` (loops allowed) that are
flux balanced and have the net reaction vectors of `β`. -/
private def realizable {n : ℕ} (G : EGraph n) : Set (G.Edge → ℝ) :=
  {β | ∃ c : G.vertices × G.vertices → ℝ, (∀ p, 0 ≤ c p) ∧
    (∀ u : G.vertices, ∑ w : G.vertices, c (w, u) = ∑ w : G.vertices, c (u, w)) ∧
    ∀ u : G.vertices, ∀ i, ∑ w : G.vertices, c (u, w) * ((w.1 i : ℝ) - u.1 i) =
      G.netReactionVector β u.1 i}

private theorem convex_realizable {n : ℕ} (G : EGraph n) : Convex ℝ (realizable G) := by
  intro β₁ hβ₁ β₂ hβ₂ a b ha hb _
  obtain ⟨c₁, h1, h2, h3⟩ := hβ₁
  obtain ⟨c₂, k1, k2, k3⟩ := hβ₂
  refine ⟨fun p => a * c₁ p + b * c₂ p, fun p => ?_, fun u => ?_, fun u i => ?_⟩
  · have := h1 p
    have := k1 p
    positivity
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h2 u, k2 u]
  · rw [netReactionVector_add, netReactionVector_smul, netReactionVector_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← h3 u i, ← k3 u i, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring

/-- Extension by zero of fluxes on ordered pairs of vertices. -/
private def extPair {n : ℕ} (G : EGraph n) (c : G.vertices × G.vertices → ℝ)
    (p : (Fin n → ℤ) × (Fin n → ℤ)) : ℝ :=
  if h : p.1 ∈ G.vertices ∧ p.2 ∈ G.vertices then c (⟨p.1, h.1⟩, ⟨p.2, h.2⟩) else 0

private theorem extPair_nonneg {n : ℕ} {G : EGraph n} {c : G.vertices × G.vertices → ℝ}
    (hc : ∀ p, 0 ≤ c p) (p : (Fin n → ℤ) × (Fin n → ℤ)) : 0 ≤ extPair G c p := by
  unfold extPair
  split_ifs
  exacts [hc _, le_rfl]

private theorem extPair_coe {n : ℕ} (G : EGraph n) (c : G.vertices × G.vertices → ℝ)
    (u w : G.vertices) : extPair G c (u.1, w.1) = c (u, w) := by
  simp [extPair, u.2, w.2]

/-- The graph of the pairs of distinct vertices carrying positive flux. -/
private def supportGraph {n : ℕ} (G : EGraph n) (c : G.vertices × G.vertices → ℝ) :
    EGraph n where
  vertices := G.vertices
  edges := by
    classical
    exact (G.vertices ×ˢ G.vertices).filter fun p => p.1 ≠ p.2 ∧ 0 < extPair G c p
  endpoints := by
    classical
    intro e he
    simp only [Finset.mem_filter, Finset.mem_product] at he
    exact he.1
  loopless := by
    classical
    intro e he
    simp only [Finset.mem_filter] at he
    exact he.2.1

private theorem sum_supportGraph {n : ℕ} (G : EGraph n) {c : G.vertices × G.vertices → ℝ}
    (hc : ∀ p, 0 ≤ c p) (φ : (Fin n → ℤ) × (Fin n → ℤ) → ℝ)
    (hφ : ∀ p, (p.1 = p.2 ∨ extPair G c p = 0) → φ p = 0) :
    ∑ e : (supportGraph G c).Edge, φ e.1 = ∑ u ∈ G.vertices, ∑ w ∈ G.vertices, φ (u, w) := by
  classical
  rw [Finset.sum_coe_sort (supportGraph G c).edges φ, ← Finset.sum_product]
  change ∑ p ∈ (G.vertices ×ˢ G.vertices).filter
    (fun p => p.1 ≠ p.2 ∧ 0 < extPair G c p), φ p = _
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with h
  · rfl
  · refine (hφ p ?_).symm
    by_cases h1 : p.1 = p.2
    · exact Or.inl h1
    · exact Or.inr (le_antisymm (not_lt.1 fun h2 => h ⟨h1, h2⟩) (extPair_nonneg hc p))

private theorem sum_vertices_eq {n : ℕ} (G : EGraph n) (f : (Fin n → ℤ) → ℝ) :
    ∑ w ∈ G.vertices, f w = ∑ w : G.vertices, f w.1 :=
  (Finset.sum_coe_sort G.vertices f).symm

/-- A realizable positive flux lies in the disguised toric flux cone. -/
private theorem mem_fluxCone_of_realizable {n : ℕ} {G : EGraph n} {β : G.Edge → ℝ}
    (hβ : Positive β) (hr : β ∈ realizable G) : β ∈ G.disguisedToricFluxCone := by
  classical
  obtain ⟨c, hc0, hcFB, hcNR⟩ := hr
  refine ⟨hβ, supportGraph G c, fun e => extPair G c e.1, fun e => ?_, fun y => ?_, ?_⟩
  · have he := e.2
    change e.1 ∈ (G.vertices ×ˢ G.vertices).filter
      (fun p => p.1 ≠ p.2 ∧ 0 < extPair G c p) at he
    exact (Finset.mem_filter.1 he).2.2
  · funext i
    by_cases hy : y ∈ G.vertices
    · rw [← hcNR ⟨y, hy⟩ i]
      have h1 := sum_supportGraph G hc0
        (fun p => if p.1 = y then extPair G c p * ((p.2 i : ℝ) - p.1 i) else 0) (by
          rintro p (hp | hp)
          · simp [hp]
          · simp [hp])
      simp only [EGraph.netReactionVector]
      rw [h1, Finset.sum_eq_single_of_mem y hy (fun u _ hu => Finset.sum_eq_zero fun w _ => by
        simp [hu]), sum_vertices_eq]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [extPair_coe G c ⟨y, hy⟩ w]
      simp
    · rw [netReactionVector_eq_zero G β hy,
        netReactionVector_eq_zero (supportGraph G c) _ (show y ∉ (supportGraph G c).vertices
          from hy)]
  · rw [isFluxBalanced_iff]
    intro y
    simp only [Finset.sum_filter]
    have hout := sum_supportGraph G hc0
      (fun p => if p.1 = y ∧ p.1 ≠ p.2 then extPair G c p else 0) (by
        rintro p (hp | hp)
        · simp [hp]
        · simp [hp])
    have hin := sum_supportGraph G hc0
      (fun p => if p.2 = y ∧ p.1 ≠ p.2 then extPair G c p else 0) (by
        rintro p (hp | hp)
        · simp [hp]
        · simp [hp])
    have hl : ∀ e : (supportGraph G c).Edge, e.1.1 ≠ e.1.2 := fun e =>
      (supportGraph G c).loopless _ e.2
    have e1 : ∑ e : (supportGraph G c).Edge, (if e.1.1 = y then extPair G c e.1 else 0) =
        ∑ e : (supportGraph G c).Edge,
          (if e.1.1 = y ∧ e.1.1 ≠ e.1.2 then extPair G c e.1 else 0) :=
      Finset.sum_congr rfl fun e _ => by simp [hl e]
    have e2 : ∑ e : (supportGraph G c).Edge, (if e.1.2 = y then extPair G c e.1 else 0) =
        ∑ e : (supportGraph G c).Edge,
          (if e.1.2 = y ∧ e.1.1 ≠ e.1.2 then extPair G c e.1 else 0) :=
      Finset.sum_congr rfl fun e _ => by simp [hl e]
    rw [e1, e2, hout, hin]
    by_cases hy : y ∈ G.vertices
    · have hFB := hcFB ⟨y, hy⟩
      have ho : ∑ u ∈ G.vertices, ∑ w ∈ G.vertices,
          (if (u, w).1 = y ∧ (u, w).1 ≠ (u, w).2 then extPair G c (u, w) else 0) =
          ∑ w : G.vertices, c (⟨y, hy⟩, w) - c (⟨y, hy⟩, ⟨y, hy⟩) := by
        rw [Finset.sum_eq_single_of_mem y hy (fun u _ hu => Finset.sum_eq_zero fun w _ => by
          simp [hu]), sum_vertices_eq]
        have hterm : ∀ w : G.vertices,
            (if ((y, w.1) : (Fin n → ℤ) × (Fin n → ℤ)).1 = y ∧
              ((y, w.1) : (Fin n → ℤ) × (Fin n → ℤ)).1 ≠ ((y, w.1) : (Fin n → ℤ) × (Fin n → ℤ)).2
              then extPair G c (y, w.1) else 0) =
            c (⟨y, hy⟩, w) - if w = ⟨y, hy⟩ then c (⟨y, hy⟩, w) else 0 := by
          intro w
          by_cases hw : w = ⟨y, hy⟩
          · subst hw
            simp
          · have hw' : y ≠ w.1 := fun h => hw (Subtype.ext h.symm)
            simp [hw, hw', extPair_coe G c ⟨y, hy⟩ w]
        rw [Finset.sum_congr rfl fun w _ => hterm w, Finset.sum_sub_distrib]
        simp
      have hi : ∑ u ∈ G.vertices, ∑ w ∈ G.vertices,
          (if (u, w).2 = y ∧ (u, w).1 ≠ (u, w).2 then extPair G c (u, w) else 0) =
          ∑ w : G.vertices, c (w, ⟨y, hy⟩) - c (⟨y, hy⟩, ⟨y, hy⟩) := by
        rw [Finset.sum_comm, Finset.sum_eq_single_of_mem y hy (fun w _ hw =>
          Finset.sum_eq_zero fun u _ => by simp [hw]), sum_vertices_eq]
        have hterm : ∀ u : G.vertices,
            (if ((u.1, y) : (Fin n → ℤ) × (Fin n → ℤ)).2 = y ∧
              ((u.1, y) : (Fin n → ℤ) × (Fin n → ℤ)).1 ≠ ((u.1, y) : (Fin n → ℤ) × (Fin n → ℤ)).2
              then extPair G c (u.1, y) else 0) =
            c (u, ⟨y, hy⟩) - if u = ⟨y, hy⟩ then c (u, ⟨y, hy⟩) else 0 := by
          intro u
          by_cases hu : u = ⟨y, hy⟩
          · subst hu
            simp
          · have hu' : u.1 ≠ y := fun h => hu (Subtype.ext h)
            simp [hu, hu', extPair_coe G c u ⟨y, hy⟩]
        rw [Finset.sum_congr rfl fun u _ => hterm u, Finset.sum_sub_distrib]
        simp
      rw [ho, hi, hFB]
    · have h0 : ∀ u w : Fin n → ℤ, u ∈ G.vertices → w ∈ G.vertices →
          (u = y ∨ w = y) → False := fun u w hu hw h => by
        rcases h with rfl | rfl
        exacts [hy hu, hy hw]
      rw [Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun w hw => by
          simp only [ite_eq_right_iff]
          exact fun h => (h0 u w hu hw (Or.inl h.1)).elim,
        Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun w hw => by
          simp only [ite_eq_right_iff]
          exact fun h => (h0 u w hu hw (Or.inr h.1)).elim]

/-! ### Eliminating the vertices of a realization outside `G` -/

/-- The invariant of the elimination: nonnegative fluxes on pairs supported in `T`, flux
balanced over `U`, with the net reaction vectors of `β`. -/
private def ElimInv {n : ℕ} (G : EGraph n) (β : G.Edge → ℝ) (U T : Finset (Fin n → ℤ))
    (Γ : (Fin n → ℤ) → (Fin n → ℤ) → ℝ) : Prop :=
  (∀ u w, 0 ≤ Γ u w) ∧ (∀ u w, Γ u w ≠ 0 → u ∈ T ∧ w ∈ T) ∧
    (∀ u, ∑ w ∈ U, Γ w u = ∑ w ∈ U, Γ u w) ∧
    ∀ u i, ∑ w ∈ U, Γ u w * ((w i : ℝ) - u i) = G.netReactionVector β u i

private theorem sum_ite_eq_zero_erase {α : Type*} [DecidableEq α] {U : Finset α} {z : α}
    (hz : z ∈ U) (f : α → ℝ) :
    ∑ w ∈ U, (if w = z then 0 else f w) = ∑ w ∈ U.erase z, f w := by
  rw [← Finset.add_sum_erase U _ hz, ite_eq_left rfl, zero_add]
  exact Finset.sum_congr rfl fun w hw => ite_eq_right (Finset.mem_erase.1 hw).1

/-- One elimination step: a vertex `z` outside `G` is removed by rerouting the flux through
it, each pair `u → z → w` getting flux `Γ u z Γ z w / τ`, where `τ` is the flux leaving `z`
other than its loop. -/
private theorem elimInv_erase {n : ℕ} {G : EGraph n} {β : G.Edge → ℝ}
    {U T : Finset (Fin n → ℤ)} (hTU : T ⊆ U) {Γ : (Fin n → ℤ) → (Fin n → ℤ) → ℝ}
    (h : ElimInv G β U T Γ) {z : Fin n → ℤ} (hzT : z ∈ T) (hzG : z ∉ G.vertices) :
    ∃ Γ', ElimInv G β U (T.erase z) Γ' := by
  classical
  obtain ⟨h0, hsupp, hFB, hNR⟩ := h
  have hzU : z ∈ U := hTU hzT
  set τ := ∑ w ∈ U.erase z, Γ z w with hτ
  have hτ0 : 0 ≤ τ := Finset.sum_nonneg fun w _ => h0 z w
  have hin : ∑ w ∈ U.erase z, Γ w z = τ := by
    have := hFB z
    rw [← Finset.add_sum_erase U _ hzU, ← Finset.add_sum_erase U (fun w => Γ z w) hzU] at this
    linarith
  have hNRz : ∀ i, ∑ w ∈ U, Γ z w * ((w i : ℝ) - z i) = 0 := fun i => by
    rw [hNR z i, netReactionVector_eq_zero G β hzG, Pi.zero_apply]
  have hzero_of : ∀ (f : (Fin n → ℤ) → ℝ), (∀ w, 0 ≤ f w) → (∀ w, f w ≠ 0 → w ∈ U) →
      ∑ w ∈ U.erase z, f w = 0 → ∀ w, w ≠ z → f w = 0 := by
    intro f hf hfU hs w hw
    by_contra hne
    have hwU := hfU w hne
    have := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => hf w).1 hs w
      (Finset.mem_erase.2 ⟨hw, hwU⟩)
    exact hne this
  have hcan1 : ∀ u, u ≠ z → Γ u z / τ * τ = Γ u z := fun u hu =>
    div_mul_cancel_of_imp fun hτ' => hzero_of (fun w => Γ w z) (fun w => h0 w z)
      (fun w hw => hTU (hsupp w z hw).1) (hin.trans hτ') u hu
  have hcan2 : ∀ w, w ≠ z → Γ z w / τ * τ = Γ z w := fun w hw =>
    div_mul_cancel_of_imp fun hτ' => hzero_of (fun w => Γ z w) (fun w => h0 z w)
      (fun w hw => hTU (hsupp z w hw).2) hτ' w hw
  refine ⟨fun u w => if u = z ∨ w = z then 0 else Γ u w + Γ u z * Γ z w / τ,
    fun u w => ?_, fun u w huw => ?_, fun u => ?_, fun u i => ?_⟩
  · dsimp only
    split_ifs
    · exact le_rfl
    · have := h0 u w
      have := h0 u z
      have := h0 z w
      positivity
  · simp only [ne_eq, ite_eq_left_iff, not_forall] at huw
    obtain ⟨hne, hval⟩ := huw
    push Not at hne
    by_cases h1 : Γ u w = 0
    · have h2 : Γ u z * Γ z w / τ ≠ 0 := by rwa [h1, zero_add] at hval
      have hu : Γ u z ≠ 0 := fun h => h2 (by rw [h, zero_mul, zero_div])
      have hw : Γ z w ≠ 0 := fun h => h2 (by rw [h, mul_zero, zero_div])
      exact ⟨Finset.mem_erase.2 ⟨hne.1, (hsupp u z hu).1⟩,
        Finset.mem_erase.2 ⟨hne.2, (hsupp z w hw).2⟩⟩
    · exact ⟨Finset.mem_erase.2 ⟨hne.1, (hsupp u w h1).1⟩,
        Finset.mem_erase.2 ⟨hne.2, (hsupp u w h1).2⟩⟩
  · dsimp only
    by_cases hu : u = z
    · simp [hu]
    · have e1 : ∑ w ∈ U, (if w = z ∨ u = z then 0 else Γ w u + Γ w z * Γ z u / τ) =
          ∑ w ∈ U.erase z, (Γ w u + Γ w z * Γ z u / τ) := by
        rw [← sum_ite_eq_zero_erase hzU]
        exact Finset.sum_congr rfl fun w _ => by simp [hu]
      have e2 : ∑ w ∈ U, (if u = z ∨ w = z then 0 else Γ u w + Γ u z * Γ z w / τ) =
          ∑ w ∈ U.erase z, (Γ u w + Γ u z * Γ z w / τ) := by
        rw [← sum_ite_eq_zero_erase hzU]
        exact Finset.sum_congr rfl fun w _ => by simp [hu]
      rw [e1, e2, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hl : ∑ w ∈ U.erase z, Γ w z * Γ z u / τ = Γ z u := by
        have : ∑ w ∈ U.erase z, Γ w z * Γ z u / τ = Γ z u / τ * ∑ w ∈ U.erase z, Γ w z := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ => by ring
        rw [this, hin, hcan2 u hu]
      have hr : ∑ w ∈ U.erase z, Γ u z * Γ z w / τ = Γ u z := by
        have : ∑ w ∈ U.erase z, Γ u z * Γ z w / τ = Γ u z / τ * ∑ w ∈ U.erase z, Γ z w := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ => by ring
        rw [this, ← hτ, hcan1 u hu]
      rw [hl, hr]
      have := hFB u
      rw [← Finset.add_sum_erase U _ hzU, ← Finset.add_sum_erase U (fun w => Γ u w) hzU] at this
      linarith
  · dsimp only
    by_cases hu : u = z
    · subst hu
      simp only [true_or, ite_true, zero_mul, Finset.sum_const_zero]
      exact (congrFun (netReactionVector_eq_zero G β hzG) i).symm
    · have e2 : ∑ w ∈ U, (if u = z ∨ w = z then 0 else Γ u w + Γ u z * Γ z w / τ) *
          ((w i : ℝ) - u i) =
          ∑ w ∈ U.erase z, (Γ u w + Γ u z * Γ z w / τ) * ((w i : ℝ) - u i) := by
        rw [← sum_ite_eq_zero_erase hzU]
        exact Finset.sum_congr rfl fun w _ => by by_cases hw : w = z <;> simp [hu, hw]
      rw [e2, ← hNR u i]
      simp only [add_mul, Finset.sum_add_distrib]
      have hz' : ∑ w ∈ U.erase z, Γ z w * ((w i : ℝ) - u i) = τ * ((z i : ℝ) - u i) := by
        have h1 := hNRz i
        rw [← Finset.add_sum_erase U _ hzU, sub_self, mul_zero, zero_add] at h1
        have : ∑ w ∈ U.erase z, Γ z w * ((w i : ℝ) - u i) =
            ∑ w ∈ U.erase z, Γ z w * ((w i : ℝ) - z i) +
              (∑ w ∈ U.erase z, Γ z w) * ((z i : ℝ) - u i) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun w _ => by ring
        rw [this, h1, zero_add]
      have hmid : ∑ w ∈ U.erase z, Γ u z * Γ z w / τ * ((w i : ℝ) - u i) =
          Γ u z * ((z i : ℝ) - u i) := by
        have : ∑ w ∈ U.erase z, Γ u z * Γ z w / τ * ((w i : ℝ) - u i) =
            Γ u z / τ * ∑ w ∈ U.erase z, Γ z w * ((w i : ℝ) - u i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ => by ring
        rw [this, hz', ← mul_assoc, hcan1 u hu]
      rw [hmid, ← Finset.add_sum_erase U (fun w => Γ u w * ((w i : ℝ) - u i)) hzU]
      ring

private theorem elimInv_sdiff {n : ℕ} {G : EGraph n} {β : G.Edge → ℝ}
    {U : Finset (Fin n → ℤ)} (R : Finset (Fin n → ℤ)) (hR : ∀ z ∈ R, z ∉ G.vertices) :
    ∀ (T : Finset (Fin n → ℤ)) (Γ : (Fin n → ℤ) → (Fin n → ℤ) → ℝ), T ⊆ U → R ⊆ T →
      ElimInv G β U T Γ → ∃ Γ', ElimInv G β U (T \ R) Γ' := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    intro T Γ _ _ h
    exact ⟨Γ, by simpa using h⟩
  | insert z R hzR ih =>
    intro T Γ hTU hRT h
    obtain ⟨Γ', h'⟩ := elimInv_erase hTU h (hRT (Finset.mem_insert_self z R))
      (hR z (Finset.mem_insert_self z R))
    obtain ⟨Γ'', h''⟩ := ih (fun w hw => hR w (Finset.mem_insert_of_mem hw)) (T.erase z) Γ'
      ((Finset.erase_subset z T).trans hTU)
      (fun w hw => Finset.mem_erase.2 ⟨fun h => hzR (h ▸ hw),
        hRT (Finset.mem_insert_of_mem hw)⟩) h'
    refine ⟨Γ'', ?_⟩
    have : T.erase z \ R = T \ insert z R := by
      ext w
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or]
      tauto
    rwa [← this]

/-- Fluxes on the edges of `H`, extended by zero to all pairs. -/
private def extEdge {n : ℕ} (H : EGraph n) (γ : H.Edge → ℝ) (u w : Fin n → ℤ) : ℝ :=
  if h : (u, w) ∈ H.edges then γ ⟨(u, w), h⟩ else 0

private theorem sum_edges_eq_sum_pairs {n : ℕ} (H : EGraph n) (γ : H.Edge → ℝ)
    {U : Finset (Fin n → ℤ)} (hU : H.vertices ⊆ U)
    (φ : (Fin n → ℤ) × (Fin n → ℤ) → ℝ → ℝ) (hφ : ∀ p, φ p 0 = 0) :
    ∑ e : H.Edge, φ e.1 (γ e) = ∑ u ∈ U, ∑ w ∈ U, φ (u, w) (extEdge H γ u w) := by
  classical
  have h1 : ∀ e : H.Edge, γ e = extEdge H γ e.1.1 e.1.2 := fun e => by
    simp [extEdge, e.2]
  rw [Finset.sum_congr rfl fun e _ => by rw [h1 e],
    Finset.sum_coe_sort H.edges (fun p => φ p (extEdge H γ p.1 p.2))]
  rw [Finset.sum_subset (s₂ := U ×ˢ U) (fun p hp => ?_) (fun p _ hp => ?_), Finset.sum_product]
  · have := H.endpoints p hp
    exact Finset.mem_product.2 ⟨hU this.1, hU this.2⟩
  · simp [extEdge, hp, hφ]

private theorem extEdge_eq_zero {n : ℕ} {H : EGraph n} {γ : H.Edge → ℝ} {u w : Fin n → ℤ}
    (h : extEdge H γ u w ≠ 0) : u ∈ H.vertices ∧ w ∈ H.vertices := by
  unfold extEdge at h
  split_ifs at h with hp
  · exact H.endpoints _ hp
  · exact absurd rfl h

/-- Every disguised toric flux is realizable by fluxes on pairs of vertices of `G`
(Craciun–Jin–Yu: the vertices of a realization outside `G` can be eliminated). -/
private theorem realizable_of_mem_fluxCone {n : ℕ} {G : EGraph n} {β : G.Edge → ℝ}
    (hβ : β ∈ G.disguisedToricFluxCone) : β ∈ realizable G := by
  classical
  obtain ⟨-, H, γ, hγ, hDE, hFBH⟩ := hβ
  set U := G.vertices ∪ H.vertices with hU_def
  have hHU : H.vertices ⊆ U := Finset.subset_union_right
  have hGU : G.vertices ⊆ U := Finset.subset_union_left
  rw [isFluxBalanced_iff] at hFBH
  have hinit : ElimInv G β U U (extEdge H γ) := by
    refine ⟨fun u w => ?_, fun u w h => ?_, fun u => ?_, fun u i => ?_⟩
    · unfold extEdge
      split_ifs
      exacts [(hγ _).le, le_rfl]
    · exact ⟨hHU (extEdge_eq_zero h).1, hHU (extEdge_eq_zero h).2⟩
    · have hout := sum_edges_eq_sum_pairs H γ hHU (fun p r => if p.1 = u then r else 0)
        (fun p => by simp)
      have hin := sum_edges_eq_sum_pairs H γ hHU (fun p r => if p.2 = u then r else 0)
        (fun p => by simp)
      have hb := hFBH u
      simp only [Finset.sum_filter] at hb
      rw [hout, hin] at hb
      by_cases hu : u ∈ U
      · rw [Finset.sum_eq_single_of_mem u hu (fun v _ hv => Finset.sum_eq_zero fun w _ => by
          simp [hv])] at hb
        rw [Finset.sum_comm, Finset.sum_eq_single_of_mem u hu (fun v _ hv =>
          Finset.sum_eq_zero fun w _ => by simp [hv])] at hb
        simpa using hb.symm
      · have h1 : ∀ w, extEdge H γ w u = 0 := fun w => by
          by_contra hne
          exact hu (hHU (extEdge_eq_zero hne).2)
        have h2 : ∀ w, extEdge H γ u w = 0 := fun w => by
          by_contra hne
          exact hu (hHU (extEdge_eq_zero hne).1)
        simp [h1, h2]
    · rw [hDE u]
      have hnr := sum_edges_eq_sum_pairs H γ hHU
        (fun p r => if p.1 = u then r * ((p.2 i : ℝ) - p.1 i) else 0) (fun p => by simp)
      simp only [EGraph.netReactionVector]
      rw [hnr]
      by_cases hu : u ∈ U
      · rw [Finset.sum_eq_single_of_mem u hu (fun v _ hv => Finset.sum_eq_zero fun w _ => by
          simp [hv])]
        exact Finset.sum_congr rfl fun w _ => by simp
      · have h2 : ∀ w, extEdge H γ u w = 0 := fun w => by
          by_contra hne
          exact hu (hHU (extEdge_eq_zero hne).1)
        rw [Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => by
          by_cases hv : v = u
          · subst hv
            simp [h2]
          · simp [hv]]
        simp [h2]
  obtain ⟨Γ, h0, hsupp, hFBΓ, hNRΓ⟩ := elimInv_sdiff (U := U) (U \ G.vertices)
    (fun z hz => (Finset.mem_sdiff.1 hz).2) U _ subset_rfl Finset.sdiff_subset hinit
  have hT : U \ (U \ G.vertices) = G.vertices := by
    rw [sdiff_sdiff_right_self]
    exact Finset.inter_eq_right.2 hGU
  rw [hT] at hsupp
  have hred : ∀ f : (Fin n → ℤ) → ℝ, (∀ w, f w ≠ 0 → w ∈ G.vertices) →
      ∑ w ∈ U, f w = ∑ w : G.vertices, f w.1 := by
    intro f hf
    rw [← sum_vertices_eq]
    exact (Finset.sum_subset hGU fun w _ hw => by
      by_contra hne
      exact hw (hf w hne)).symm
  refine ⟨fun p => Γ p.1.1 p.2.1, fun p => h0 _ _, fun u => ?_, fun u i => ?_⟩
  · have := hFBΓ u.1
    rw [hred (fun w => Γ w u.1) (fun w hw => (hsupp w u.1 hw).1),
      hred (fun w => Γ u.1 w) (fun w hw => (hsupp u.1 w hw).2)] at this
    exact this
  · have := hNRΓ u.1 i
    rw [hred (fun w => Γ u.1 w * ((w i : ℝ) - u.1 i)) (fun w hw =>
      (hsupp u.1 w (left_ne_zero_of_mul hw)).2)] at this
    exact this

/-! ### Finitely generated cones are closed -/

/-- Conic Carathéodory: a nonnegative combination of finitely many vectors is a nonnegative
combination of a linearly independent subfamily. -/
private theorem exists_linearIndependent_nonneg {ι Z : Type*} [Fintype ι]
    [AddCommGroup Z] [Module ℝ Z] (v : ι → Z) (N : ℕ) :
    ∀ c : ι → ℝ, (Finset.univ.filter fun i => c i ≠ 0).card ≤ N → (∀ i, 0 ≤ c i) →
      ∃ s : Finset ι, LinearIndependent ℝ (fun i : s => v i) ∧
        ∃ d : s → ℝ, (∀ i, 0 ≤ d i) ∧ ∑ i, c i • v i = ∑ i, d i • v i := by
  classical
  induction N with
  | zero =>
    intro c hc _
    have hc0 : ∀ i, c i = 0 := by
      intro i
      by_contra h
      have hi : i ∈ Finset.univ.filter fun i => c i ≠ 0 :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
      have := Finset.card_pos.2 ⟨i, hi⟩
      omega
    refine ⟨∅, linearIndependent_empty_type, fun _ => 0, fun _ => le_rfl, ?_⟩
    simp [hc0]
  | succ N ih =>
    intro c hc hc0
    set s := Finset.univ.filter fun i => c i ≠ 0 with hs
    have hsum_s : ∀ f : ι → Z, (∀ i, c i = 0 → f i = 0) → ∑ i, f i = ∑ i : s, f i := by
      intro f hf
      rw [Finset.sum_coe_sort s f]
      refine (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hf i ?_).symm
      by_contra h
      exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    by_cases hli : LinearIndependent ℝ (fun i : s => v i)
    · refine ⟨s, hli, fun i => c i, fun i => hc0 i, ?_⟩
      exact hsum_s (fun i => c i • v i) fun i hi => by rw [hi, zero_smul]
    · obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hli
      obtain ⟨g', hg', i₁, hi₁⟩ : ∃ g' : s → ℝ, ∑ i, g' i • v i = 0 ∧ ∃ i, 0 < g' i := by
        rcases lt_or_gt_of_ne hi₀ with h | h
        · refine ⟨fun i => -g i, ?_, i₀, neg_pos.2 h⟩
          simp only [neg_smul, Finset.sum_neg_distrib, hg, neg_zero]
        · exact ⟨g, hg, i₀, h⟩
      set G' : ι → ℝ := fun i => if h : i ∈ s then g' ⟨i, h⟩ else 0 with hG'
      have hG'v : ∑ i, G' i • v i = 0 := by
        rw [hsum_s (fun i => G' i • v i) fun i hi => by
          have : i ∉ s := fun h => (Finset.mem_filter.1 h).2 hi
          simp [hG', this]]
        rw [← hg']
        exact Finset.sum_congr rfl fun i _ => by simp [hG', i.2]
      have hG's : ∀ i, G' i ≠ 0 → i ∈ s := fun i hi => by
        by_contra h
        exact hi (by simp [hG', h])
      set P := Finset.univ.filter fun i => 0 < G' i with hP
      have hPne : P.Nonempty :=
        ⟨i₁.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [hG', i₁.2] using hi₁⟩⟩
      obtain ⟨i₂, hi₂P, hmin⟩ := P.exists_min_image (fun i => c i / G' i) hPne
      have hi₂ : 0 < G' i₂ := (Finset.mem_filter.1 hi₂P).2
      set t := c i₂ / G' i₂ with ht
      have ht0 : 0 ≤ t := div_nonneg (hc0 i₂) hi₂.le
      set c' : ι → ℝ := fun i => c i - t * G' i with hc'
      have hc'0 : ∀ i, 0 ≤ c' i := by
        intro i
        simp only [hc']
        by_cases hpos : 0 < G' i
        · have := hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hpos⟩)
          rw [le_div_iff₀ hpos] at this
          linarith
        · have : t * G' i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 (not_lt.1 hpos)
          linarith [hc0 i]
      have hc'i₂ : c' i₂ = 0 := by
        simp only [hc', ht]
        rw [div_mul_cancel₀ _ hi₂.ne', sub_self]
      have hsupp : (Finset.univ.filter fun i => c' i ≠ 0) ⊆ s.erase i₂ := by
        intro i hi
        have hi' := (Finset.mem_filter.1 hi).2
        refine Finset.mem_erase.2 ⟨fun h => hi' (h ▸ hc'i₂), ?_⟩
        by_contra hni
        have hc0i : c i = 0 := by
          by_contra h
          exact hni (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        have hG0 : G' i = 0 := by
          by_contra h
          exact hni (hG's i h)
        exact hi' (by simp [hc', hc0i, hG0])
      have hcard : (Finset.univ.filter fun i => c' i ≠ 0).card ≤ N := by
        have h1 := Finset.card_le_card hsupp
        have h2 := Finset.card_erase_of_mem (hG's i₂ hi₂.ne')
        omega
      obtain ⟨s', hs', d, hd, hsum⟩ := ih c' hcard hc'0
      refine ⟨s', hs', d, hd, ?_⟩
      rw [← hsum]
      have : ∑ i, c' i • v i = ∑ i, c i • v i - t • ∑ i, G' i • v i := by
        simp only [hc', sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
      rw [this, hG'v, smul_zero, sub_zero]

/-- The nonnegative combinations of finitely many vectors of a real normed space form a closed
set. -/
private theorem isClosed_nonneg_combinations {ι Z : Type*} [Fintype ι] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (v : ι → Z) :
    IsClosed {z | ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i • v i = z} := by
  classical
  have key : {z | ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i • v i = z} =
      ⋃ s : {s : Finset ι // LinearIndependent ℝ (fun i : s => v i)},
        Fintype.linearCombination ℝ (fun i : s.1 => v i) '' {d | ∀ i, 0 ≤ d i} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨s, hs, d, hd, hsum⟩ := exists_linearIndependent_nonneg v _ c le_rfl hc
      exact ⟨⟨s, hs⟩, d, hd, by rw [Fintype.linearCombination_apply, hsum]⟩
    · rintro ⟨⟨s, hs⟩, d, hd, rfl⟩
      refine ⟨fun i => if h : i ∈ s then d ⟨i, h⟩ else 0, fun i => ?_, ?_⟩
      · dsimp only
        split_ifs
        exacts [hd _, le_rfl]
      · rw [Fintype.linearCombination_apply]
        rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by simp [hi]),
          ← Finset.sum_coe_sort s]
        exact Finset.sum_congr rfl fun i _ => by simp [i.2]
  rw [key]
  refine isClosed_iUnion_of_finite fun s => ?_
  have hemb := LinearMap.isClosedEmbedding_of_injective
    (f := Fintype.linearCombination ℝ (fun i : s.1 => v i))
    (LinearMap.ker_eq_bot.2 s.2.fintypeLinearCombination_injective)
  have hcl : IsClosed {d : s.1 → ℝ | ∀ i, 0 ≤ d i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  exact hemb.isClosedMap _ hcl

private theorem isClosed_realizable {n : ℕ} (G : EGraph n) : IsClosed (realizable G) := by
  classical
  set v : G.vertices × G.vertices → (G.vertices → Fin n → ℝ) × (G.vertices → ℝ) := fun p =>
    (fun u i => if u = p.1 then ((p.2.1 i : ℝ) - p.1.1 i) else 0,
      fun u => (if u = p.2 then 1 else 0) - (if u = p.1 then 1 else 0)) with hv
  set A : (G.Edge → ℝ) → (G.vertices → Fin n → ℝ) × (G.vertices → ℝ) :=
    fun β => (fun u i => G.netReactionVector β u.1 i, 0) with hA_def
  have hA : Continuous A := by
    refine Continuous.prodMk (continuous_pi fun u => continuous_pi fun i => ?_) continuous_const
    simp only [netReactionVector_apply]
    exact continuous_finsetSum _ fun e _ => (continuous_apply e).mul continuous_const
  have hcomb : ∀ c : G.vertices × G.vertices → ℝ, ∑ p, c p • v p =
      (fun u i => ∑ w : G.vertices, c (u, w) * ((w.1 i : ℝ) - u.1 i),
        fun u => ∑ w : G.vertices, c (w, u) - ∑ w : G.vertices, c (u, w)) := by
    intro c
    refine Prod.ext (funext fun u => funext fun i => ?_) (funext fun u => ?_)
    · simp only [hv, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Fintype.sum_prod_type, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      simp
    · simp only [hv, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Fintype.sum_prod_type, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_comm]
        simp
      · simp
  have hre : realizable G = A ⁻¹' {z | ∃ c : G.vertices × G.vertices → ℝ,
      (∀ p, 0 ≤ c p) ∧ ∑ p, c p • v p = z} := by
    ext β
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hcomb]
    constructor
    · rintro ⟨c, hc0, hFB, hNR⟩
      refine ⟨c, hc0, Prod.ext (funext fun u => funext fun i => hNR u i) (funext fun u => ?_)⟩
      change (∑ w : G.vertices, c (w, u) - ∑ w : G.vertices, c (u, w)) = (0 : G.vertices → ℝ) u
      rw [Pi.zero_apply, sub_eq_zero]
      exact hFB u
    · rintro ⟨c, hc0, hsum⟩
      refine ⟨c, hc0, fun u => ?_, fun u i => ?_⟩
      · have := congrFun (congrArg Prod.snd hsum) u
        simp only [hA_def, Pi.zero_apply, sub_eq_zero] at this
        exact this
      · exact congrFun (congrFun (congrArg Prod.fst hsum) u) i
  rw [hre]
  exact (isClosed_nonneg_combinations v).preimage hA

/-- The disguised toric flux cone is the realizable cone cut by the open orthant. -/
private theorem disguisedToricFluxCone_eq {n : ℕ} (G : EGraph n) :
    G.disguisedToricFluxCone = realizable G ∩ {β | Positive β} := by
  ext β
  exact ⟨fun h => ⟨realizable_of_mem_fluxCone h, h.1⟩,
    fun h => mem_fluxCone_of_realizable h.2 h.1⟩

private theorem convex_positive {ι : Type*} : Convex ℝ {x : ι → ℝ | Positive x} := by
  intro x hx y hy a b ha hb hab i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases ha.lt_or_eq with ha' | rfl
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx i)) (mul_nonneg hb (hy i).le)
  · rw [zero_add] at hab
    rw [hab, zero_mul, zero_add, one_mul]
    exact hy i

private theorem convex_disguisedToricFluxCone {n : ℕ} (G : EGraph n) :
    Convex ℝ G.disguisedToricFluxCone := by
  rw [disguisedToricFluxCone_eq]
  exact (convex_realizable G).inter convex_positive

private theorem convex_positiveClass {n : ℕ} (G : EGraph n) (x₀ : Fin n → ℝ) :
    Convex ℝ (G.positiveClass x₀) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_positive hx.1 hy.1 ha hb hab, ?_⟩
  replace hx := hx.2
  replace hy := hy.2
  have : a • x + b • y - x₀ = a • (x - x₀) + b • (y - x₀) := by
    have hx₀ : x₀ = a • x₀ + b • x₀ := by rw [← add_smul, hab, one_smul]
    conv_lhs => rw [hx₀]
    rw [smul_sub, smul_sub]
    abel
  rw [this]
  exact G.stoichiometricSubspace.add_mem (G.stoichiometricSubspace.smul_mem a hx)
    (G.stoichiometricSubspace.smul_mem b hy)

/-! ### Closed convex sets with interior points are manifolds with boundary -/

/-- The closed half-space `{x | 0 ≤ x 0}` of `Fin m → ℝ`. -/
private def halfSpace (m : ℕ) [NeZero m] : Set (Fin m → ℝ) := {x | 0 ≤ x 0}

/-- The first standard basis vector of `Fin m → ℝ`. -/
private def e₀ (m : ℕ) [NeZero m] : Fin m → ℝ := Pi.single 0 1

private theorem e₀_zero (m : ℕ) [NeZero m] : e₀ m 0 = 1 := by simp [e₀]

/-- An open partial homeomorphism of subtypes built from maps of the ambient spaces. -/
private def chartOfMaps {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : X → Y) (g : Y → X) (hfA : ∀ x ∈ A, f x ∈ B)
    (hgB : ∀ y ∈ B, g y ∈ A) (S : Set X) (T : Set Y) (hS : IsOpen S) (hT : IsOpen T)
    (hST : ∀ x ∈ S, f x ∈ T) (hTS : ∀ y ∈ T, g y ∈ S) (hgf : ∀ x ∈ S, g (f x) = x)
    (hfg : ∀ y ∈ T, f (g y) = y) (hf : ContinuousOn f S) (hg : ContinuousOn g T) :
    OpenPartialHomeomorph A B where
  toFun x := ⟨f x.1, hfA x.1 x.2⟩
  invFun y := ⟨g y.1, hgB y.1 y.2⟩
  source := {x | x.1 ∈ S}
  target := {y | y.1 ∈ T}
  map_source' x hx := hST x.1 hx
  map_target' y hy := hTS y.1 hy
  left_inv' x hx := Subtype.ext (hgf x.1 hx)
  right_inv' y hy := Subtype.ext (hfg y.1 hy)
  open_source := hS.preimage continuous_subtype_val
  open_target := hT.preimage continuous_subtype_val
  continuousOn_toFun := by
    refine (Topology.IsInducing.subtypeVal.continuousOn_iff).2 ?_
    exact hf.comp continuous_subtype_val.continuousOn fun x hx => hx
  continuousOn_invFun := by
    refine (Topology.IsInducing.subtypeVal.continuousOn_iff).2 ?_
    exact hg.comp continuous_subtype_val.continuousOn fun y hy => hy

private theorem mem_chartOfMaps_source {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : X → Y) (g : Y → X) (hfA : ∀ x ∈ A, f x ∈ B)
    (hgB : ∀ y ∈ B, g y ∈ A) (S : Set X) (T : Set Y) (hS : IsOpen S) (hT : IsOpen T)
    (hST : ∀ x ∈ S, f x ∈ T) (hTS : ∀ y ∈ T, g y ∈ S) (hgf : ∀ x ∈ S, g (f x) = x)
    (hfg : ∀ y ∈ T, f (g y) = y) (hf : ContinuousOn f S) (hg : ContinuousOn g T)
    (x : A) (hx : x.1 ∈ S) :
    x ∈ (chartOfMaps f g hfA hgB S T hS hT hST hTS hgf hfg hf hg).source :=
  hx

/-- Replace the first coordinate `v 0` by `exp (v 0)`. -/
private def expChart {m : ℕ} [NeZero m] (v : Fin m → ℝ) : Fin m → ℝ :=
  v + (Real.exp (v 0) - v 0) • e₀ m

/-- Replace the first coordinate `x 0` by `log (x 0)`. -/
private def logChart {m : ℕ} [NeZero m] (x : Fin m → ℝ) : Fin m → ℝ :=
  x + (Real.log (x 0) - x 0) • e₀ m

private theorem expChart_zero {m : ℕ} [NeZero m] (v : Fin m → ℝ) :
    expChart v 0 = Real.exp (v 0) := by
  simp [expChart, e₀_zero]

private theorem logChart_zero {m : ℕ} [NeZero m] (x : Fin m → ℝ) :
    logChart x 0 = Real.log (x 0) := by
  simp [logChart, e₀_zero]

private theorem logChart_expChart {m : ℕ} [NeZero m] (v : Fin m → ℝ) :
    logChart (expChart v) = v := by
  rw [logChart, expChart_zero, Real.log_exp, expChart]
  module

private theorem expChart_logChart {m : ℕ} [NeZero m] {x : Fin m → ℝ} (hx : 0 < x 0) :
    expChart (logChart x) = x := by
  rw [expChart, logChart_zero, Real.exp_log hx, logChart]
  module

private theorem continuous_expChart {m : ℕ} [NeZero m] : Continuous (expChart (m := m)) :=
  continuous_id.add (((Real.continuous_exp.comp (continuous_apply 0)).sub
    (continuous_apply 0)).smul continuous_const)

private theorem continuousOn_logChart {m : ℕ} [NeZero m] :
    ContinuousOn (logChart (m := m)) {x | 0 < x 0} := by
  change ContinuousOn (fun x : Fin m → ℝ => x + (Real.log (x 0) - x 0) • e₀ m) {x | 0 < x 0}
  have h1 : ContinuousOn (fun x : Fin m → ℝ => Real.log (x 0) - x 0) {x | 0 < x 0} :=
    (Real.continuousOn_log.comp (continuous_apply 0).continuousOn
      fun x hx => (ne_of_gt hx)).sub (continuous_apply 0).continuousOn
  exact continuousOn_id.add (h1.smul continuousOn_const)

/-- `logChart` corrected to stay in `K`. -/
private def logChartIn {m : ℕ} [NeZero m] (K : Set (Fin m → ℝ)) (p x : Fin m → ℝ) :
    Fin m → ℝ := by
  classical
  exact if logChart x ∈ K then logChart x else p

private theorem logChartIn_mem {m : ℕ} [NeZero m] {K : Set (Fin m → ℝ)} {p : Fin m → ℝ}
    (hp : p ∈ K) (x : Fin m → ℝ) : logChartIn K p x ∈ K := by
  unfold logChartIn
  split_ifs with h
  exacts [h, hp]

private theorem logChartIn_eq {m : ℕ} [NeZero m] {K : Set (Fin m → ℝ)} (p : Fin m → ℝ)
    {x : Fin m → ℝ} (hx : logChart x ∈ K) : logChartIn K p x = logChart x := by
  unfold logChartIn
  exact ite_eq_left hx

/-- A chart at an interior point: replace the first coordinate `v 0` by `exp (v 0)`. -/
private theorem exists_chart_of_mem_interior {m : ℕ} [NeZero m] {K : Set (Fin m → ℝ)}
    {p : Fin m → ℝ} (hp : p ∈ K) (hpi : p ∈ interior K) :
    ∃ e : OpenPartialHomeomorph K (halfSpace m), (⟨p, hp⟩ : K) ∈ e.source := by
  have hTo : IsOpen ({x : Fin m → ℝ | 0 < x 0} ∩ logChart ⁻¹' interior K) :=
    continuousOn_logChart.isOpen_inter_preimage (isOpen_lt continuous_const (continuous_apply 0))
      isOpen_interior
  have hT : ∀ x ∈ {x : Fin m → ℝ | 0 < x 0} ∩ logChart ⁻¹' interior K,
      logChartIn K p x = logChart x := fun x hx => logChartIn_eq p (interior_subset hx.2)
  refine ⟨chartOfMaps (A := K) (B := halfSpace m) expChart (logChartIn K p) (fun v _ => ?_)
    (fun x _ => logChartIn_mem hp x) (interior K)
    ({x : Fin m → ℝ | 0 < x 0} ∩ logChart ⁻¹' interior K) isOpen_interior hTo (fun v hv => ?_)
    (fun x hx => ?_) (fun v hv => ?_) (fun x hx => ?_) continuous_expChart.continuousOn ?_,
    mem_chartOfMaps_source _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpi⟩
  · change 0 ≤ expChart v 0
    rw [expChart_zero]
    exact (Real.exp_pos _).le
  · refine ⟨show 0 < expChart v 0 by rw [expChart_zero]; exact Real.exp_pos _, ?_⟩
    change logChart (expChart v) ∈ interior K
    rw [logChart_expChart]
    exact hv
  · rw [hT x hx]
    exact hx.2
  · have hv' : expChart v ∈ {x : Fin m → ℝ | 0 < x 0} ∩ logChart ⁻¹' interior K :=
      ⟨show 0 < expChart v 0 by rw [expChart_zero]; exact Real.exp_pos _,
        show logChart (expChart v) ∈ interior K by rw [logChart_expChart]; exact hv⟩
    rw [hT _ hv', logChart_expChart]
  · rw [hT x hx, expChart_logChart hx.1]
  · exact (continuousOn_logChart.mono fun x
      (hx : x ∈ {x : Fin m → ℝ | 0 < x 0} ∩ logChart ⁻¹' interior K) => hx.1).congr
      fun x hx => hT x hx

/-- The point on the ray through `x` with first coordinate replaced by `s`. -/
private def radBase {m : ℕ} [NeZero m] (s : ℝ) (x : Fin m → ℝ) : Fin m → ℝ :=
  x + (s - x 0) • e₀ m

/-- The radial chart centred at `c` for the gauge `μ`. -/
private def radChart {m : ℕ} [NeZero m] (μ : (Fin m → ℝ) → ℝ) (c : Fin m → ℝ) (s : ℝ)
    (v : Fin m → ℝ) : Fin m → ℝ :=
  (s / (v - c) 0) • (v - c) + (1 - μ (v - c) - s / (v - c) 0 * (v - c) 0) • e₀ m

/-- The inverse of the radial chart. -/
private def radInv {m : ℕ} [NeZero m] (μ : (Fin m → ℝ) → ℝ) (c : Fin m → ℝ) (s : ℝ)
    (x : Fin m → ℝ) : Fin m → ℝ :=
  c + (max (1 - x 0) 0 / μ (radBase s x)) • radBase s x

private theorem radBase_zero {m : ℕ} [NeZero m] (s : ℝ) (x : Fin m → ℝ) :
    radBase s x 0 = s := by
  simp [radBase, e₀_zero]

private theorem radChart_zero {m : ℕ} [NeZero m] (μ : (Fin m → ℝ) → ℝ) (c : Fin m → ℝ)
    (s : ℝ) (v : Fin m → ℝ) : radChart μ c s v 0 = 1 - μ (v - c) := by
  simp only [radChart, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e₀_zero]
  ring

private theorem radBase_radChart {m : ℕ} [NeZero m] (μ : (Fin m → ℝ) → ℝ) (c : Fin m → ℝ)
    (s : ℝ) {v : Fin m → ℝ} (hv : (v - c) 0 ≠ 0) :
    radBase s (radChart μ c s v) = (s / (v - c) 0) • (v - c) := by
  rw [radBase, radChart_zero μ c s v, radChart, div_mul_cancel₀ _ hv]
  module

/-- A chart at a boundary point `p`, centred at an interior point `c` with
`(p - c) 0 ≠ 0`: radial projection along rays from `c`, with the first coordinate replaced
by `1 - μ`, where `μ` is the gauge of `K - c`. -/
private theorem exists_chart_of_notMem_interior {m : ℕ} [NeZero m] {K : Set (Fin m → ℝ)}
    (hKc : IsClosed K) (hKv : Convex ℝ K) {c : Fin m → ℝ} (hc : c ∈ interior K)
    {p : Fin m → ℝ} (hp : p ∈ K) (hpi : p ∉ interior K) (hs : (p - c) 0 ≠ 0) :
    ∃ e : OpenPartialHomeomorph K (halfSpace m), (⟨p, hp⟩ : K) ∈ e.source := by
  set s := (p - c) 0 with hs_def
  set Kc : Set (Fin m → ℝ) := (fun w => c + w) ⁻¹' K with hKc_def
  have hconv : Convex ℝ Kc := hKv.translate_preimage_right c
  have hnhds : Kc ∈ 𝓝 (0 : Fin m → ℝ) := by
    have := (continuous_const.add continuous_id : Continuous fun w : Fin m → ℝ => c + w)
    refine this.continuousAt.preimage_mem_nhds ?_
    simpa using mem_interior_iff_mem_nhds.1 hc
  have hcl : IsClosed Kc := hKc.preimage (continuous_const.add continuous_id)
  set μ := gauge Kc with hμ
  have hμc : Continuous μ := continuous_gauge hconv hnhds
  have hμ0 : ∀ w, 0 ≤ μ w := fun w => gauge_nonneg w
  have hμK : ∀ w, μ w ≤ 1 ↔ c + w ∈ K := fun w => by
    rw [hμ, gauge_le_one_iff_mem_closure hconv hnhds, hcl.closure_eq]
    rfl
  have hμsmul : ∀ (r : ℝ) (w : Fin m → ℝ), 0 ≤ r → μ (r • w) = r * μ w := fun r w hr => by
    rw [hμ, gauge_smul_of_nonneg hr, smul_eq_mul]
  have hμp : μ (p - c) = 1 := by
    refine le_antisymm ((hμK _).2 (by simpa using hp)) ?_
    by_contra hlt
    push Not at hlt
    have hint : p - c ∈ interior Kc := (gauge_lt_one_iff_mem_interior hconv hnhds).1 hlt
    apply hpi
    rw [mem_interior_iff_mem_nhds] at hint ⊢
    have := (continuous_id.sub continuous_const : Continuous fun x : Fin m → ℝ => x - c)
      |>.continuousAt.preimage_mem_nhds (x := p) hint
    refine Filter.mem_of_superset this fun x hx => ?_
    simpa [hKc_def] using hx
  have hpos_of : ∀ {a : ℝ}, 0 < a / s → 0 < s / a := fun {a} h => by
    rw [div_pos_iff] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨h2, h1⟩
  have hχK : ∀ v ∈ K, 0 ≤ radChart μ c s v 0 := by
    intro v hv
    have hle := (hμK (v - c)).2 (by simpa using hv)
    rw [radChart_zero μ c s v]
    linarith
  have hξK : ∀ x, 0 ≤ x 0 → radInv μ c s x ∈ K := by
    intro x hx
    have hr : 0 ≤ max (1 - x 0) 0 / μ (radBase s x) := div_nonneg (le_max_right _ _) (hμ0 _)
    have : μ ((max (1 - x 0) 0 / μ (radBase s x)) • radBase s x) ≤ 1 := by
      rw [hμsmul _ _ hr]
      by_cases hb0' : μ (radBase s x) = 0
      · rw [hb0', mul_zero]
        exact zero_le_one
      · rw [div_mul_cancel₀ _ hb0']
        exact max_le (by linarith) zero_le_one
    exact (hμK _).1 this
  have hΩo : IsOpen {v : Fin m → ℝ | 0 < (v - c) 0 / s ∧ 0 < μ (v - c)} := by
    change IsOpen ({v : Fin m → ℝ | 0 < (v - c) 0 / s} ∩ {v | 0 < μ (v - c)})
    have hc0 : Continuous fun v : Fin m → ℝ => (v - c) 0 := by fun_prop
    refine (isOpen_lt continuous_const (hc0.div_const s)).inter (isOpen_lt continuous_const ?_)
    exact hμc.comp (continuous_id.sub continuous_const)
  have hbc : Continuous (radBase (m := m) s) := continuous_id.add
    ((continuous_const.sub (continuous_apply 0)).smul continuous_const)
  have hΘo : IsOpen {x : Fin m → ℝ | x 0 < 1 ∧ 0 < μ (radBase s x)} :=
    show IsOpen ({x : Fin m → ℝ | x 0 < 1} ∩ {x | 0 < μ (radBase s x)}) from
      (isOpen_lt (continuous_apply 0) continuous_const).inter
        (isOpen_lt continuous_const (hμc.comp hbc))
  have hne0 : ∀ v : Fin m → ℝ, 0 < (v - c) 0 / s → (v - c) 0 ≠ 0 := fun v hv h => by
    rw [h, zero_div] at hv
    exact lt_irrefl _ hv
  have hr_pos : ∀ x : Fin m → ℝ, x 0 < 1 → 0 < μ (radBase s x) →
      0 < max (1 - x 0) 0 / μ (radBase s x) := fun x h1 h2 => by
    rw [max_eq_left (by linarith)]
    exact div_pos (by linarith) h2
  have hr_mul : ∀ x : Fin m → ℝ, x 0 < 1 → 0 < μ (radBase s x) →
      max (1 - x 0) 0 / μ (radBase s x) * μ (radBase s x) = 1 - x 0 := fun x h1 h2 => by
    rw [div_mul_cancel₀ _ h2.ne', max_eq_left (by linarith)]
  have hw : ∀ x : Fin m → ℝ, radInv μ c s x - c =
      (max (1 - x 0) 0 / μ (radBase s x)) • radBase s x := fun x => by
    simp [radInv]
  refine ⟨chartOfMaps (A := K) (B := halfSpace m) (radChart μ c s) (radInv μ c s) hχK
    (fun x hx => hξK x hx) _ _ hΩo hΘo (fun v hv => ?_) (fun x hx => ?_) (fun v hv => ?_)
    (fun x hx => ?_) ?_ ?_, mem_chartOfMaps_source _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_⟩
  · -- the chart maps its source into its target
    have h0 := hne0 v hv.1
    refine ⟨by rw [radChart_zero μ c s v]; linarith [hv.2], ?_⟩
    rw [radBase_radChart μ c s h0, hμsmul _ _ (hpos_of hv.1).le]
    exact mul_pos (hpos_of hv.1) hv.2
  · -- the inverse maps the target into the source
    have hr := hr_pos x hx.1 hx.2
    have hw0 : (radInv μ c s x - c) 0 = max (1 - x 0) 0 / μ (radBase s x) * s := by
      rw [hw, Pi.smul_apply, radBase_zero, smul_eq_mul]
    refine ⟨?_, ?_⟩
    · rw [hw0, mul_div_assoc, div_self hs, mul_one]
      exact hr
    · rw [hw, hμsmul _ _ hr.le, hr_mul x hx.1 hx.2]
      linarith [hx.1]
  · -- left inverse
    have h0 := hne0 v hv.1
    have hpos := hpos_of hv.1
    rw [radInv, radBase_radChart μ c s h0, radChart_zero μ c s v, hμsmul _ _ hpos.le,
      sub_sub_cancel, max_eq_left (hμ0 _), smul_smul]
    have hμv : μ (v - c) ≠ 0 := hv.2.ne'
    have : μ (v - c) / (s / (v - c) 0 * μ (v - c)) * (s / (v - c) 0) = 1 := by
      field_simp
    rw [this, one_smul]
    abel
  · -- right inverse
    have hr := hr_pos x hx.1 hx.2
    have hw0 : (radInv μ c s x - c) 0 = max (1 - x 0) 0 / μ (radBase s x) * s := by
      rw [hw, Pi.smul_apply, radBase_zero, smul_eq_mul]
    have hr0 := hr.ne'
    have hm0 : max (1 - x 0) 0 ≠ 0 := by
      rw [max_eq_left (by linarith [hx.1])]
      linarith [hx.1]
    have hμb : μ (radBase s x) ≠ 0 := hx.2.ne'
    rw [radChart, hw0, hw, hμsmul _ _ hr.le, hr_mul x hx.1 hx.2, smul_smul]
    have h1 : s / (max (1 - x 0) 0 / μ (radBase s x) * s) *
        (max (1 - x 0) 0 / μ (radBase s x)) = 1 := by
      field_simp
    have h2 : s / (max (1 - x 0) 0 / μ (radBase s x) * s) *
        (max (1 - x 0) 0 / μ (radBase s x) * s) = s := by
      field_simp
    rw [h1, h2, one_smul, radBase]
    module
  · -- continuity of the chart
    have hc0 : Continuous fun v : Fin m → ℝ => (v - c) 0 := by fun_prop
    have hB : Continuous fun v : Fin m → ℝ => v - c := by fun_prop
    have hM : Continuous fun v : Fin m → ℝ => μ (v - c) := hμc.comp hB
    have hA : ContinuousOn (fun v : Fin m → ℝ => s / (v - c) 0)
        {v : Fin m → ℝ | 0 < (v - c) 0 / s ∧ 0 < μ (v - c)} :=
      continuousOn_const.div hc0.continuousOn fun v hv => hne0 v hv.1
    change ContinuousOn (fun v => (s / (v - c) 0) • (v - c) +
      (1 - μ (v - c) - s / (v - c) 0 * (v - c) 0) • e₀ m) _
    exact (hA.smul hB.continuousOn).add (((continuousOn_const.sub hM.continuousOn).sub
      (hA.mul hc0.continuousOn)).smul continuousOn_const)
  · -- continuity of the inverse
    have hX : Continuous fun x : Fin m → ℝ => max (1 - x 0) 0 := by fun_prop
    have hMb : Continuous fun x => μ (radBase s x) := hμc.comp hbc
    change ContinuousOn (fun x => c + (max (1 - x 0) 0 / μ (radBase s x)) • radBase s x)
      {x : Fin m → ℝ | x 0 < 1 ∧ 0 < μ (radBase s x)}
    exact continuousOn_const.add ((hX.continuousOn.div hMb.continuousOn
      fun x (hx : x ∈ {x : Fin m → ℝ | x 0 < 1 ∧ 0 < μ (radBase s x)}) => hx.2.ne').smul
        hbc.continuousOn)
  · -- `p` lies in the source
    refine ⟨?_, ?_⟩
    · change 0 < (p - c) 0 / s
      rw [← hs_def, div_self hs]
      exact one_pos
    · change 0 < μ (p - c)
      rw [hμp]
      exact one_pos

/-- Every point of a closed convex subset of `Fin m → ℝ` with an interior point has a chart to
the closed half-space. -/
private theorem exists_chart {m : ℕ} [NeZero m] {K : Set (Fin m → ℝ)} (hKc : IsClosed K)
    (hKv : Convex ℝ K) (hKi : (interior K).Nonempty) {p : Fin m → ℝ} (hp : p ∈ K) :
    ∃ e : OpenPartialHomeomorph K (halfSpace m), (⟨p, hp⟩ : K) ∈ e.source := by
  by_cases hpi : p ∈ interior K
  · exact exists_chart_of_mem_interior hp hpi
  · obtain ⟨c₀, hc₀⟩ := hKi
    by_cases h0 : (p - c₀) 0 = 0
    · -- move the centre slightly along the first coordinate
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), c₀ + t • e₀ m ∈ interior K := by
        have hcont : Continuous fun t : ℝ => c₀ + t • e₀ m :=
          continuous_const.add (continuous_id.smul continuous_const)
        exact hcont.continuousAt.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds hc₀)
      obtain ⟨t, ht0, ht⟩ := hev.exists_gt
      refine exists_chart_of_notMem_interior hKc hKv ht hp hpi ?_
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e₀_zero, mul_one]
      have : p 0 - c₀ 0 = 0 := by simpa using h0
      intro h
      linarith
    · exact exists_chart_of_notMem_interior hKc hKv hc₀ hp hpi h0

/-! ### Assembling the conclusions -/

private theorem smul_mem_fluxCone {n : ℕ} {G : EGraph n} {β : G.Edge → ℝ}
    (hβ : β ∈ G.disguisedToricFluxCone) {t : ℝ} (ht : 0 < t) :
    t • β ∈ G.disguisedToricFluxCone := by
  obtain ⟨hβpos, H, γ, hγ, hDE, hFB⟩ := hβ
  refine ⟨fun e => mul_pos ht (hβpos e), H, t • γ, fun e => mul_pos ht (hγ e), fun y => ?_, ?_⟩
  · rw [netReactionVector_smul, netReactionVector_smul, hDE y]
  · rw [isFluxBalanced_iff] at hFB ⊢
    intro y
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hFB y]

private theorem nonempty_fluxCone {n : ℕ} {G : EGraph n}
    (hk : ∀ κ : G.Edge → ℝ, Positive κ → G.kineticSubspace κ = G.stoichiometricSubspace)
    (hne : G.disguisedToricLocus.Nonempty) : G.disguisedToricFluxCone.Nonempty := by
  obtain ⟨κ, hκ⟩ := hne
  have hx₀ : Positive (fun _ : Fin n => (1 : ℝ)) := fun _ => one_pos
  exact ⟨_, ((fluxRateHomeomorph hk hx₀).symm ⟨κ, hκ⟩).2.2⟩

private theorem contractibleSpace_locus {n : ℕ} {G : EGraph n}
    (hk : ∀ κ : G.Edge → ℝ, Positive κ → G.kineticSubspace κ = G.stoichiometricSubspace)
    (hne : G.disguisedToricLocus.Nonempty) : ContractibleSpace G.disguisedToricLocus := by
  have hx₀ : Positive (fun _ : Fin n => (1 : ℝ)) := fun _ => one_pos
  set P := G.positiveClass (fun _ : Fin n => (1 : ℝ))
  have hconv : Convex ℝ (P ×ˢ G.disguisedToricFluxCone) :=
    (convex_positiveClass G _).prod (convex_disguisedToricFluxCone G)
  obtain ⟨β, hβ⟩ := nonempty_fluxCone hk hne
  have hP : (fun _ : Fin n => (1 : ℝ)) ∈ P := ⟨hx₀, by simp⟩
  have := hconv.contractibleSpace ⟨(_, β), hP, hβ⟩
  have : ContractibleSpace (P × G.disguisedToricFluxCone) :=
    (Homeomorph.Set.prod P G.disguisedToricFluxCone).symm.contractibleSpace
  exact (fluxRateHomeomorph hk hx₀).symm.contractibleSpace

private theorem manifoldWithBoundary_of {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] (d : ℕ)
    (h0 : d = 0 → Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 0)) M))
    (hs : ∀ k : ℕ, d = k + 1 → Nonempty (ChartedSpace (EuclideanHalfSpace (k + 1)) M)) :
    ManifoldWithBoundary d M := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  cases d with
  | zero => exact h0 rfl
  | succ k => exact hs k rfl

/-- A charted space from a chart at every point. -/
private theorem nonempty_chartedSpace {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
    (h : ∀ x : M, ∃ e : OpenPartialHomeomorph M H, x ∈ e.source) :
    Nonempty (ChartedSpace H M) :=
  ⟨{ atlas := {e | ∃ x, e = Classical.choose (h x)}
     chartAt := fun x => Classical.choose (h x)
     mem_chart_source := fun x => Classical.choose_spec (h x)
     chart_mem_atlas := fun x => ⟨x, rfl⟩ }⟩

private theorem isOpen_positive {ι : Type*} [Finite ι] : IsOpen {x : ι → ℝ | Positive x} := by
  have : {x : ι → ℝ | Positive x} = ⋂ i, {x | 0 < x i} := by
    ext x
    simp [Positive]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

/-- The span of the disguised toric flux cone is spanned, as an affine space, by the cone. -/
private theorem affineSpan_fluxCone_eq_top {n : ℕ} (G : EGraph n)
    (hne : G.disguisedToricFluxCone.Nonempty) :
    affineSpan ℝ (((↑) : Submodule.span ℝ G.disguisedToricFluxCone → G.Edge → ℝ) ⁻¹'
      G.disguisedToricFluxCone) = ⊤ := by
  set V := Submodule.span ℝ G.disguisedToricFluxCone
  set F : Set V := ((↑) : V → G.Edge → ℝ) ⁻¹' G.disguisedToricFluxCone with hF
  obtain ⟨β, hβ⟩ := hne
  set b : V := ⟨β, Submodule.subset_span hβ⟩
  have hb : b ∈ F := hβ
  have h2b : (2 : ℝ) • b ∈ F := smul_mem_fluxCone hβ two_pos
  have h0 : (0 : V) ∈ affineSpan ℝ F := by
    have := AffineMap.lineMap_mem_affineSpan_pair (k := ℝ) (-1 : ℝ) b ((2 : ℝ) • b)
    have heq : AffineMap.lineMap b ((2 : ℝ) • b) (-1 : ℝ) = (0 : V) := by
      rw [AffineMap.lineMap_apply]
      simp only [vsub_eq_sub, vadd_eq_add]
      module
    rw [heq] at this
    exact affineSpan_pair_le_of_mem_of_mem (mem_affineSpan ℝ hb) (mem_affineSpan ℝ h2b) this
  have hspan : Submodule.span ℝ F = ⊤ := Submodule.span_span_coe_preimage
  rw [← affineSpan_insert_eq_affineSpan ℝ h0]
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _
    (Set.insert_nonempty _ _)]
  rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert _ _)]
  refine eq_top_iff.2 (hspan ▸ Submodule.span_mono ?_)
  intro x hx
  exact ⟨x, Set.mem_insert_of_mem _ hx, by simp⟩

/-- `{x | 0 ≤ x 0}` in `Fin m → ℝ` is homeomorphic to Mathlib's Euclidean half-space. -/
private def halfSpaceHomeomorph (m : ℕ) [NeZero m] :
    halfSpace m ≃ₜ EuclideanHalfSpace m :=
  Homeomorph.subtype (EuclideanSpace.equiv (Fin m) ℝ).symm.toHomeomorph fun x => by
    simp [halfSpace]

private theorem chartedSpace_locus {n : ℕ} {G : EGraph n}
    (hk : ∀ κ : G.Edge → ℝ, Positive κ → G.kineticSubspace κ = G.stoichiometricSubspace)
    (hne : G.disguisedToricLocus.Nonempty) (k : ℕ)
    (hd : Module.finrank ℝ G.stoichiometricSubspace +
      Module.finrank ℝ (Submodule.span ℝ G.disguisedToricFluxCone) = k + 1) :
    Nonempty (ChartedSpace (EuclideanHalfSpace (k + 1)) G.disguisedToricLocus) := by
  classical
  set x₀ : Fin n → ℝ := fun _ => 1 with hx₀_def
  have hx₀ : Positive x₀ := fun _ => one_pos
  set S := G.stoichiometricSubspace
  set V := Submodule.span ℝ G.disguisedToricFluxCone
  set Ψ := fluxRateHomeomorph hk hx₀
  -- the ambient space `S × V` and coordinates on it
  have hdim : Module.finrank ℝ (S × V) = Module.finrank ℝ (Fin (k + 1) → ℝ) := by
    rw [Module.finrank_prod, hd, Module.finrank_fin_fun]
  set T : (S × V) ≃L[ℝ] (Fin (k + 1) → ℝ) := ContinuousLinearEquiv.ofFinrankEq hdim
  set K' : Set (S × V) := {q | (q.2 : G.Edge → ℝ) ∈ realizable G} with hK'
  set K₁ : Set (Fin (k + 1) → ℝ) := T '' K' with hK₁
  have hK'c : IsClosed K' :=
    (isClosed_realizable G).preimage (continuous_subtype_val.comp continuous_snd)
  have hK'v : Convex ℝ K' := by
    intro q hq q' hq' a b ha hb hab
    exact convex_realizable G hq hq' ha hb hab
  have hK₁c : IsClosed K₁ := T.toHomeomorph.isClosedMap _ hK'c
  have hK₁v : Convex ℝ K₁ := hK'v.linear_image T.toLinearMap
  have hK'i : (interior K').Nonempty := by
    set FV : Set V := ((↑) : V → G.Edge → ℝ) ⁻¹' G.disguisedToricFluxCone
    have hFVc : Convex ℝ FV := (convex_disguisedToricFluxCone G).linear_preimage V.subtype
    have hFVi : (interior FV).Nonempty := by
      rw [hFVc.interior_nonempty_iff_affineSpan_eq_top]
      exact affineSpan_fluxCone_eq_top G (nonempty_fluxCone hk hne)
    obtain ⟨b, hb⟩ := hFVi
    refine ⟨(0, b), ?_⟩
    have hsub : (Set.univ : Set S) ×ˢ FV ⊆ K' := fun q hq =>
      (disguisedToricFluxCone_eq G ▸ hq.2 : (q.2 : G.Edge → ℝ) ∈
        realizable G ∩ {β | Positive β}).1
    refine interior_mono hsub ?_
    rw [interior_prod_eq, interior_univ]
    exact ⟨Set.mem_univ _, hb⟩
  have hK₁i : (interior K₁).Nonempty := by
    obtain ⟨q, hq⟩ := hK'i
    refine ⟨T q, ?_⟩
    have him : T '' interior K' = interior (T '' K') := T.toHomeomorph.image_interior K'
    rw [hK₁, ← him]
    exact ⟨q, hq, rfl⟩
  -- the embedding of `P × F` into `K₁`
  have hjmem : ∀ p : G.positiveClass x₀ × G.disguisedToricFluxCone,
      T (⟨p.1.1 - x₀, p.1.2.2⟩, ⟨p.2.1, Submodule.subset_span p.2.2⟩) ∈ K₁ := fun p =>
    ⟨_, (disguisedToricFluxCone_eq G ▸ p.2.2 : p.2.1 ∈ realizable G ∩ {β | Positive β}).1,
      rfl⟩
  set j : G.positiveClass x₀ × G.disguisedToricFluxCone → K₁ := fun p =>
    ⟨T (⟨p.1.1 - x₀, p.1.2.2⟩, ⟨p.2.1, Submodule.subset_span p.2.2⟩), hjmem p⟩ with hj_def
  set g : K₁ → (Fin n → ℝ) × (G.Edge → ℝ) := fun y =>
    (x₀ + ((T.symm y.1).1 : Fin n → ℝ), ((T.symm y.1).2 : G.Edge → ℝ)) with hg_def
  have hgc : Continuous g := by
    refine Continuous.prodMk (continuous_const.add ?_) ?_
    · exact continuous_subtype_val.comp (continuous_fst.comp
        (T.symm.continuous.comp continuous_subtype_val))
    · exact continuous_subtype_val.comp (continuous_snd.comp
        (T.symm.continuous.comp continuous_subtype_val))
  have hgj : g ∘ j = Prod.map Subtype.val Subtype.val := by
    funext p
    simp [hg_def, hj_def]
    rfl
  have hjc : Continuous j := by
    refine Continuous.subtype_mk (T.continuous.comp (Continuous.prodMk ?_ ?_)) _
    · exact ((continuous_subtype_val.comp continuous_fst).sub continuous_const).subtype_mk _
    · exact (continuous_subtype_val.comp continuous_snd).subtype_mk _
  have hjind : Topology.IsInducing j := by
    refine Topology.IsInducing.of_comp hjc hgc ?_
    rw [hgj]
    exact Topology.IsInducing.subtypeVal.prodMap Topology.IsInducing.subtypeVal
  have hjinj : Function.Injective j := by
    intro p p' h
    have := congrArg g h
    have h' : Prod.map Subtype.val Subtype.val p = Prod.map Subtype.val Subtype.val p' := by
      rw [← hgj]
      exact this
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h')) (Subtype.ext (congrArg Prod.snd h'))
  have hjrange : Set.range j = {y : K₁ | Positive (g y).1 ∧ Positive (g y).2} := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      have := congrFun hgj p
      simp only [Function.comp_apply] at this
      rw [Set.mem_ofPred_eq, this]
      exact ⟨p.1.2.1, p.2.2.1⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨q, hq, hqy⟩ := y.2
      have hTq : T.symm y.1 = q := by rw [← hqy, T.symm_apply_apply]
      have hβ : (g y).2 ∈ G.disguisedToricFluxCone := by
        rw [disguisedToricFluxCone_eq]
        refine ⟨?_, h2⟩
        simp only [hg_def, hTq]
        exact hq
      have hx : (g y).1 ∈ G.positiveClass x₀ := by
        refine ⟨h1, ?_⟩
        simp only [hg_def, add_sub_cancel_left]
        exact (T.symm y.1).1.2
      refine ⟨(⟨_, hx⟩, ⟨_, hβ⟩), Subtype.ext ?_⟩
      have hpair : ((⟨(g y).1 - x₀, hx.2⟩, ⟨(g y).2, Submodule.subset_span hβ⟩) : S × V) =
          T.symm y.1 := by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · simp [hg_def]
        · simp [hg_def]
      change T (⟨(g y).1 - x₀, hx.2⟩, ⟨(g y).2, Submodule.subset_span hβ⟩) = y.1
      rw [hpair, T.apply_symm_apply]
  have hjopen : IsOpen (Set.range j) := by
    rw [hjrange]
    exact (isOpen_positive.preimage (continuous_fst.comp hgc)).inter
      (isOpen_positive.preimage (continuous_snd.comp hgc))
  have hjemb : Topology.IsOpenEmbedding j :=
    ⟨⟨hjind, hjinj⟩, hjopen⟩
  have hθ : Topology.IsOpenEmbedding (j ∘ Ψ.symm) := hjemb.comp Ψ.symm.isOpenEmbedding
  have : Nonempty G.disguisedToricLocus := hne.to_subtype
  refine nonempty_chartedSpace fun κ => ?_
  obtain ⟨e, he⟩ := exists_chart hK₁c hK₁v hK₁i (j (Ψ.symm κ)).2
  refine ⟨(hθ.toOpenPartialHomeomorph _).trans
    (e.trans (halfSpaceHomeomorph (k + 1)).toOpenPartialHomeomorph), ?_⟩
  refine ⟨Set.mem_univ _, ?_⟩
  refine ⟨?_, Set.mem_univ _⟩
  simpa using he

private theorem chartedSpace_locus_zero {n : ℕ} {G : EGraph n}
    (hk : ∀ κ : G.Edge → ℝ, Positive κ → G.kineticSubspace κ = G.stoichiometricSubspace)
    (hne : G.disguisedToricLocus.Nonempty)
    (hd : Module.finrank ℝ G.stoichiometricSubspace +
      Module.finrank ℝ (Submodule.span ℝ G.disguisedToricFluxCone) = 0) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 0)) G.disguisedToricLocus) := by
  have hV : Submodule.span ℝ G.disguisedToricFluxCone = ⊥ :=
    Submodule.finrank_eq_zero.1 (by omega)
  have hE : IsEmpty G.Edge := by
    refine ⟨fun e => ?_⟩
    obtain ⟨β, hβ⟩ := nonempty_fluxCone hk hne
    have hmem : β ∈ Submodule.span ℝ G.disguisedToricFluxCone := Submodule.subset_span hβ
    rw [hV, Submodule.mem_bot] at hmem
    have := hβ.1 e
    rw [hmem] at this
    exact lt_irrefl _ this
  have : Subsingleton G.disguisedToricLocus := ⟨fun a b => Subtype.ext (funext fun e =>
    (hE.false e).elim)⟩
  have : Nonempty G.disguisedToricLocus := hne.to_subtype
  have : Unique G.disguisedToricLocus := uniqueOfSubsingleton (Classical.arbitrary _)
  have : Unique (EuclideanSpace ℝ (Fin 0)) := uniqueOfSubsingleton 0
  exact ⟨(Homeomorph.homeomorphOfUnique G.disguisedToricLocus
    (EuclideanSpace ℝ (Fin 0))).toOpenPartialHomeomorph.singletonChartedSpace (by simp)⟩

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
public theorem fluxParametrization (n : ℕ) (G : EGraph n)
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
      G.disguisedToricLocus := by
  refine ⟨fun x₀ hx₀ => ⟨fluxRateHomeomorph h_kinetic hx₀,
    fluxRateHomeomorph_apply h_kinetic hx₀⟩, contractibleSpace_locus h_kinetic h_nonempty, ?_⟩
  exact manifoldWithBoundary_of _ (chartedSpace_locus_zero h_kinetic h_nonempty)
    (chartedSpace_locus h_kinetic h_nonempty)

end

end WantedExt.Biology.DisguisedToricFluxParametrizationWanted
