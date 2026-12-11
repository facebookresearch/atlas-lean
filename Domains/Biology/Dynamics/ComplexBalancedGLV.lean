/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Order.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import MathlibExt.Dynamics.PolynomialNetworks.RealExponent
import Domains.Biology.Dynamics.ComplexBalanced
import Domains.Biology.Dynamics.DeficiencyZero.Integration
import Domains.Biology.Dynamics.DeficiencyZero.RankIdentities
import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
import MathlibExt.Dynamics.PolynomialNetworks.DeficiencyZero
import MathlibExt.Dynamics.PolynomialNetworks.MassAction
import MathlibExt.Analysis.ODE.LaSalle
import MathlibExt.Analysis.ODE.MaximalSolution
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global stability of complex-balanced generalized Lotka–Volterra systems

An E-graph `G` is a directed graph whose vertices `yᵢ` are points of `ℝⁿ`. With edge weights
`κᵢⱼ > 0` it generates the generalized Lotka–Volterra system `dx/dt = diag(x) f_(G,κ)(x)` on the
positive orthant, where `f_(G,κ)(x) = ∑_{(i, j) ∈ E} κᵢⱼ x^{yᵢ} (yⱼ - yᵢ)` and the exponents are
any real vectors. Let `S` be the span of the edge vectors `yⱼ - yᵢ`. If the system has a positive
complex-balanced state `x*`, its positive steady states are the `z` with `log z - log x* ∈ S⊥`;
they are all complex balanced, each compatibility manifold `{x > 0 | log x - log x₀ ∈ S}` holds
exactly one of them, and it attracts every positive solution in that manifold. The same holds for
`dx/dt = D diag(x) f_(G,κ)(x)` with `D` a positive diagonal matrix, whose invariant sets are the
`{x > 0 | log x - log x₀ ∈ D S}`. A positive complex-balanced state exists for every choice of
weights exactly when `G` is weakly reversible and has deficiency zero. For deficiency zero
without weak reversibility there is no positive steady state and no periodic positive solution.
(After Rojas La Luz, Yu and Craciun.)

## Main definitions

* `EGraph n V`: an E-graph in `ℝⁿ` with vertex type `V`.
* `EGraph.network G`: the reaction network with real exponents of `G`, one reaction `yᵢ → yⱼ` per
  edge. Its mass-action field (`RealExponentNetwork.massActionField`) with rates `κ` is the
  function `f_(G,κ)`, and its stoichiometric subspace and weak reversibility
  (`RealExponentNetwork.stoichiometricSubspace`, `RealExponentNetwork.IsWeaklyReversible`) are
  those of `G`.
* `EGraph.glvField G κ d x`: the vector field `D diag(x) f_(G,κ)(x)`, `D = diag(d)`.
* `EGraph.IsComplexBalanced`, `EGraph.deficiency`.

## Main results

* `hasDerivAt_exp_iff_polyexponential`: in the coordinates `ξ = log x`, the generalized
  Lotka–Volterra system (scaled by `D`) is the polyexponential system
  `dξ/dt = D ∑ κᵢⱼ e^{⟨yᵢ, ξ⟩} (yⱼ - yᵢ)`.
* `globalStability`: the steady states, their complex balance, one steady state in each
  compatibility manifold attracting the positive solutions there, and the same for the scaled
  systems with the invariant sets `exp(log x₀ + D S)`.
* `forall_exists_isComplexBalanced_iff`: complex balance for every choice of weights exactly for
  weakly reversible E-graphs of deficiency zero.
* `deficiencyZero`: the two cases of deficiency zero.

## Implementation notes

* The auxiliary reaction network has the vertices of `G` as species and one reaction `eᵢ → eⱼ`
  for each edge `(i, j)`. At the concentrations `cᵢ = x^{yᵢ}` its mass-action field `F` satisfies
  `∑ᵢ Fᵢ yᵢ = f_(G,κ)(x)`, its complex balance is that of `G` at `x`, and its Horn–Jackson rate
  relative to `x*` is `f_(G,κ)(x) · (log x - log x*)`. So the Horn–Jackson inequality and its
  equality case (`helmholtzRate_nonpos`, `helmholtzRate_eq_zero_iff`) give the Lyapunov
  inequality, and main's description of the positive equilibria of a complex-balanced network
  (`positiveEquilibria_eq`, `isComplexBalanced_of_massActionField_eq_zero`) gives the steady
  states.
* Dynamics: in the coordinates `ξ = log x` the scaled system is `dξ/dt = D f_(G,κ)(e^ξ)`, whose
  solutions stay in `ξ₀ + D S`. The function `∑ₖ (ξₖ - ζₖ)² / dₖ`, for a steady state `ζ` in
  logarithmic coordinates, does not increase along solutions; its sublevel sets are compact, so
  solutions exist on `[0, ∞)` (`ode_maximal_solution_exit_compact`), and LaSalle's invariance
  principle (`tendsto_of_lasalle`) gives the convergence. Each `ξ₀ + D S` meets `ξ* + S⊥` in
  exactly one point, because `s ↦ ((D s) · w)_{w ∈ S}` is injective from `S` to its dual.
* Deficiency: with `Y : ℝ^V → ℝⁿ`, `eᵢ ↦ yᵢ`, and `Δ` the span of the `eⱼ - eᵢ`, the deficiency
  is `dim (ker Y ∩ Δ)` (by main's `finrank_span_incidence_eq`). The auxiliary network has
  deficiency zero, as its complexes are unit vectors, and its steady states are complex balanced,
  so the deficiency-zero theorem (`existsUnique_equilibrium`) gives it a positive
  complex-balanced state `c`. Complex balance of `G` at `x` then becomes the linear system
  `log x · (yⱼ - yᵢ) = log cⱼ - log cᵢ`, solvable for every `c` exactly when `ker Y ∩ Δ = 0`.
  Without weak reversibility, a periodic solution would give, integrating `d(log x)/dt` over a
  period, positive weights `αᵢⱼ` with `∑ αᵢⱼ (yⱼ - yᵢ) = 0`, so a positive steady state of the
  auxiliary network, which main's `not_exists_positive_equilibrium` excludes.

## References

* D. Rojas La Luz, P. Y. Yu and G. Craciun, *Generalized Lotka–Volterra systems and complex
  balanced polyexponential systems*, SIAM Journal on Applied Mathematics 86 (2026) 371–388;
  numbering of arXiv:2412.13367 (the version read).
-/

@[expose] public section

namespace Domains.Biology.Dynamics.ComplexBalancedGLV

open Finset Filter Topology
open MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics (RealExponentNetwork)

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- **E-graph.** An E-graph in $\mathbb{R}^n$ on the vertex type `V` is a directed graph whose
vertices are points of $\mathbb{R}^n$: an injective position map $V \to \mathbb{R}^n$, which
places the vertices at distinct points $y_i$, and a finite set of edges $(i, j) \in V \times V$
with no self-loops $(i, i)$.

Source: introduced here, for the Euclidean embedded graphs of D. Rojas La Luz, P. Y. Yu and G.
Craciun, *Generalized Lotka–Volterra systems and complex balanced polyexponential systems*, SIAM
Journal on Applied Mathematics 86 (2026) 371–388; numbering of arXiv:2412.13367 (the version read),
Definition 2.1, which is stated there for a finite set of vertices $V \subset \mathbb{R}^n$. -/
structure EGraph (n : ℕ) (V : Type*) where
  /-- The position of each vertex in $\mathbb{R}^n$. -/
  vertex : V → Fin n → ℝ
  vertex_injective : Function.Injective vertex
  /-- The directed edges. -/
  edges : Finset (V × V)
  fst_ne_snd : ∀ e ∈ edges, e.1 ≠ e.2

namespace EGraph

variable (G : EGraph n V)

/-- **Real-exponent reaction network of an E-graph.** For an E-graph `G` with vertex positions
$y_i$, `G.network` is the reaction network on the species $1, \dots, n$ with one reaction for each
edge $(i, j)$ of `G`, turning the source complex $y_i$ into the product complex $y_j$.

Source: introduced here, for the reading of E-graphs as reaction networks in D. Rojas La Luz,
P. Y. Yu and G. Craciun, *Generalized Lotka–Volterra systems and complex balanced polyexponential
systems*, SIAM Journal on Applied Mathematics 86 (2026) 371–388; numbering of arXiv:2412.13367
(the version read), Section 2: by Remark 2.3, the function $f_{(G,\kappa)}$ of Definition 2.2 is
the right-hand side of the mass-action system of this network, and the stoichiometric subspace
(Definition 2.5) and weak reversibility (after Definition 2.1) are those of reaction network
theory. -/
def network : RealExponentNetwork (Fin n) G.edges where
  src e := G.vertex e.1.1
  prod e := G.vertex e.1.2

-- `f_(G,κ)`: the mass-action field of `G.network`, with rate `κ e` on the reaction of edge `e`.
private noncomputable def field (κ : V × V → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  G.network.massActionField (fun e => κ e.1) x

omit [Fintype V] [DecidableEq V] in
private lemma field_eq_sum (κ : V × V → ℝ) (x : Fin n → ℝ) :
    G.field κ x =
      ∑ e ∈ G.edges, (κ e * ∏ k, x k ^ G.vertex e.1 k) • (G.vertex e.2 - G.vertex e.1) := by
  simp only [field, RealExponentNetwork.massActionField, RealExponentNetwork.reactionVector,
    network]
  exact Finset.sum_coe_sort G.edges
    (fun e => (κ e * ∏ k, x k ^ G.vertex e.1 k) • (G.vertex e.2 - G.vertex e.1))

omit [Fintype V] [DecidableEq V] in
private lemma network_stoichiometricSubspace :
    G.network.stoichiometricSubspace =
      Submodule.span ℝ ((fun e : V × V => G.vertex e.2 - G.vertex e.1) '' (G.edges : Set (V × V)))
    := by
  simp only [RealExponentNetwork.stoichiometricSubspace, network]
  congr 1
  ext v
  simp [RealExponentNetwork.reactionVector]

/-- **Generalized Lotka–Volterra field, scaled by a diagonal matrix.** For an E-graph `G`, edge
weights $\kappa$, a vector $d \in \mathbb{R}^n$ and $x \in \mathbb{R}^n$, `G.glvField κ d x` is
the vector with coordinates $d_k x_k f_{(G,\kappa)}(x)_k$, that is,
$D \operatorname{diag}(x) f_{(G,\kappa)}(x)$ with $D = \operatorname{diag}(d)$, where
$f_{(G,\kappa)}(x) = \sum_{(i, j) \in E} \kappa_{ij} x^{y_i} (y_j - y_i)$, with $y_i$ the vertex
positions, is the mass-action field of `G.network` with rate $\kappa_{ij}$ on the reaction of the
edge $(i, j)$. Here $x^{y_i} = \prod_k x_k^{(y_i)_k}$ is a product of real powers:
$t^a = \exp(a \log t)$ for $t > 0$, $0^0 = 1$, $0^a = 0$ for $a \ne 0$, and
$(-t)^a = t^a \cos(a \pi)$ for $t > 0$. For $d = 1$ it is the generalized Lotka–Volterra system
$dx/dt = \operatorname{diag}(x) f_{(G,\kappa)}(x)$ generated by $(G, \kappa)$.

Source: introduced here, for the generalized Lotka–Volterra system generated by $(G, \kappa)$ and
its scaled form $dx/dt = D \operatorname{diag}(x) f_{(G,\kappa)}(x)$ in D. Rojas La Luz,
P. Y. Yu and G. Craciun, *Generalized Lotka–Volterra systems and complex balanced polyexponential
systems*, SIAM Journal on Applied Mathematics 86 (2026) 371–388; numbering of arXiv:2412.13367
(the version read), Definition 2.2 and Theorem 4.9, which are stated there on the positive
orthant, for positive edge weights and positive diagonal matrices $D$. -/
noncomputable def glvField (κ : V × V → ℝ) (d x : Fin n → ℝ) : Fin n → ℝ :=
  fun k => d k * x k * G.network.massActionField (fun e => κ e.1) x k

omit [Fintype V] [DecidableEq V] in
private lemma glvField_apply (κ : V × V → ℝ) (d x : Fin n → ℝ) (k : Fin n) :
    G.glvField κ d x k = d k * x k * G.field κ x k := rfl

/-- **Complex-balanced state.** For an E-graph `G` with vertex positions $y_i$, edge weights
$\kappa$ and $x \in \mathbb{R}^n$, `G.IsComplexBalanced κ x` holds when at every vertex $i$ the
outflow equals the inflow:
$\sum_{(i, j) \in E} \kappa_{ij} x^{y_i} = \sum_{(j, i) \in E} \kappa_{ji} x^{y_j}$, where
$x^y = \prod_k x_k^{y_k}$ is a product of real powers: $t^a = \exp(a \log t)$ for $t > 0$,
$0^0 = 1$, $0^a = 0$ for $a \ne 0$, and $(-t)^a = t^a \cos(a \pi)$ for $t > 0$.

Source: introduced here, for the complex balanced steady states of D. Rojas La Luz, P. Y. Yu and G.
Craciun, *Generalized Lotka–Volterra systems and complex balanced polyexponential systems*, SIAM
Journal on Applied Mathematics 86 (2026) 371–388; numbering of arXiv:2412.13367 (the version read),
Definition 4.3, Equation (12), which is stated there for positive edge weights and $x$ in the
positive orthant. -/
def IsComplexBalanced (κ : V × V → ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ v, ∑ e ∈ G.edges.filter (fun e => e.1 = v), κ e * ∏ k, x k ^ G.vertex e.1 k =
    ∑ e ∈ G.edges.filter (fun e => e.2 = v), κ e * ∏ k, x k ^ G.vertex e.1 k

-- Every edge `(i, j)` lies on a directed cycle of `G`: a directed path of edges leads from `j`
-- back to `i`.
private def IsWR : Prop :=
  ∀ e ∈ G.edges, Relation.ReflTransGen (fun u v => (u, v) ∈ G.edges) e.2 e.1

omit [Fintype V] [DecidableEq V] in
-- With injective positions, weak reversibility of the network is that of the edges.
private lemma network_isWeaklyReversible_iff : G.network.IsWeaklyReversible ↔ G.IsWR := by
  constructor
  · intro h e he
    have key : ∀ y y' : Fin n → ℝ, Relation.ReflTransGen G.network.Reacts y y' →
        ∀ u v, y = G.vertex u → y' = G.vertex v →
          Relation.ReflTransGen (fun a b => (a, b) ∈ G.edges) u v := by
      intro y y' hyy'
      induction hyy' using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro u v hu hv
        rw [G.vertex_injective (hu.symm.trans hv)]
      | head hstep _ ih =>
        intro u v hu hv
        obtain ⟨r, hra, hrb⟩ := hstep
        have hu' : r.1.1 = u := G.vertex_injective (hra.trans hu)
        exact Relation.ReflTransGen.head (hu' ▸ r.2) (ih r.1.2 v hrb.symm hv)
    exact key _ _ (h ⟨e, he⟩) e.2 e.1 rfl rfl
  · intro h r
    exact (h r.1 r.2).lift G.vertex (fun a b hab => ⟨⟨(a, b), hab⟩, rfl, rfl⟩)

/-- **Deficiency of an E-graph.** For an E-graph `G` with $m$ vertices, `G.deficiency` is
$\delta = m - \ell - \dim S$, where $\ell$ is the number of connected components of the undirected
graph on the vertices in which $i \ne j$ are adjacent when $(i, j)$ or $(j, i)$ is an edge, and
$S$ is the stoichiometric subspace of `G.network`, the span of the edge vectors $y_j - y_i$ (with
$y_i$ the vertex positions).

Source: D. Rojas La Luz, P. Y. Yu and G. Craciun, *Generalized Lotka–Volterra systems and complex
balanced polyexponential systems*, SIAM Journal on Applied Mathematics 86 (2026) 371–388;
numbering of arXiv:2412.13367 (the version read), Definition 2.6. -/
noncomputable def deficiency : ℤ :=
  (Fintype.card V : ℤ) -
    Nat.card (SimpleGraph.fromRel fun u v : V => (u, v) ∈ G.edges).ConnectedComponent -
    Module.finrank ℝ G.network.stoichiometricSubspace

end EGraph

/-! ### The auxiliary reaction network

The vertices of `G` become the species of a reaction network whose complexes are the unit
vectors: edge `(i, j)` becomes the reaction `eᵢ → eⱼ`. Its mass-action field at `c ∈ ℝ^V` is
`∑ κᵢⱼ cᵢ (eⱼ - eᵢ)`, and with `cᵢ = x^{yᵢ}` its complex balance is that of `G`. -/

namespace EGraph

variable (G : EGraph n V)

/-- The auxiliary network: species the vertices, reaction `e` from `e_{e.1}` to `e_{e.2}`. -/
private def aux : ReactionNetwork V G.edges where
  src r := Pi.single r.1.1 1
  prod r := Pi.single r.1.2 1

/-- The monomials `x^{yᵢ}`, as concentrations of the auxiliary network. -/
private noncomputable def mono (x : Fin n → ℝ) : V → ℝ := fun v => ∏ k, x k ^ G.vertex v k

private lemma prod_pow_single (c : V → ℝ) (i : V) :
    ∏ s, c s ^ ((Pi.single i 1 : V → ℕ) s) = c i := by
  rw [Fintype.prod_eq_single i (fun s hs => by simp [hs])]
  simp

private lemma aux_rate (κ : V × V → ℝ) (c : V → ℝ) (r : G.edges) :
    G.aux.rate (fun r => κ r.1) c r = κ r.1 * c r.1.1 := by
  simp only [ReactionNetwork.rate, aux, prod_pow_single]

private lemma aux_massActionField (κ : V × V → ℝ) (c : V → ℝ) (v : V) :
    G.aux.massActionField (fun r => κ r.1) c v =
      ∑ r : G.edges, κ r.1 * c r.1.1 *
        ((Pi.single r.1.2 (1 : ℝ) : V → ℝ) v - (Pi.single r.1.1 (1 : ℝ) : V → ℝ) v) := by
  simp only [ReactionNetwork.massActionField, aux, prod_pow_single]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  simp only [Pi.single_apply]
  split_ifs <;> simp

-- The image of the auxiliary mass-action field under `eᵢ ↦ yᵢ` is the field of `G`.
private lemma sum_aux_smul_vertex (κ : V × V → ℝ) (x : Fin n → ℝ) :
    ∑ v, G.aux.massActionField (fun r => κ r.1) (G.mono x) v • G.vertex v = G.field κ x := by
  simp only [aux_massActionField, Finset.sum_smul]
  rw [Finset.sum_comm]
  rw [field_eq_sum, ← Finset.sum_coe_sort G.edges]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [mul_smul, ← Finset.smul_sum, sub_smul, Finset.sum_sub_distrib, Pi.single_apply,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mono]

omit [Fintype V] [DecidableEq V] in
private lemma log_mono {x : Fin n → ℝ} (hx : ∀ k, 0 < x k) (v : V) :
    Real.log (G.mono x v) = ∑ k, G.vertex v k * Real.log (x k) := by
  rw [mono, Real.log_prod (fun k _ => (Real.rpow_pos_of_pos (hx k) _).ne')]
  exact Finset.sum_congr rfl fun k _ => Real.log_rpow (hx k) _

omit [Fintype V] [DecidableEq V] in
private lemma mono_pos {x : Fin n → ℝ} (hx : ∀ k, 0 < x k) (v : V) : 0 < G.mono x v :=
  Finset.prod_pos fun k _ => Real.rpow_pos_of_pos (hx k) _

-- **The Lyapunov identity.** The Horn–Jackson rate of the auxiliary network at `mono x`
-- relative to `mono x*` is `f(x) · (log x - log x*)`.
private lemma helmholtzRate_aux {x xs : Fin n → ℝ} (hx : ∀ k, 0 < x k) (hxs : ∀ k, 0 < xs k)
    (κ : V × V → ℝ) :
    G.aux.helmholtzRate (fun r => κ r.1) (G.mono xs) (G.mono x) =
      G.field κ x ⬝ᵥ fun k => Real.log (x k) - Real.log (xs k) := by
  have hlog : ∀ v, Real.log (G.mono x v) - Real.log (G.mono xs v) =
      (fun k => Real.log (x k) - Real.log (xs k)) ⬝ᵥ G.vertex v := by
    intro v
    rw [log_mono G hx, log_mono G hxs, ← Finset.sum_sub_distrib, dotProduct]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [ReactionNetwork.helmholtzRate, hlog]
  rw [← sum_aux_smul_vertex G κ x]
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun k v => G.aux.massActionField (fun r => κ r.1) (G.mono x) v * G.vertex v k *
      (Real.log (x k) - Real.log (xs k)))]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k _ => by ring

/-! ### Steady states -/

section SteadyStates

variable {G : EGraph n V} {κ : V × V → ℝ}

omit [Fintype V] [DecidableEq V] in
private lemma forall_mem_span_image {W α : Type*} [Fintype W] (s : Set α) (f : α → W → ℝ)
    (u : W → ℝ) :
    (∀ v ∈ Submodule.span ℝ (f '' s), u ⬝ᵥ v = 0) ↔ ∀ a ∈ s, u ⬝ᵥ f a = 0 := by
  constructor
  · intro h a ha
    exact h _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  · intro h v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨a, ha, rfl⟩ := hv
      exact h a ha
    | zero => exact dotProduct_zero _
    | add u w _ _ hu hw => rw [dotProduct_add, hu, hw, add_zero]
    | smul c u _ hu => rw [dotProduct_smul, hu, smul_zero]

private lemma dotProduct_aux_reactionVector (u : V → ℝ) (r : G.edges) :
    u ⬝ᵥ (fun s => ((G.aux.prod r s : ℕ) : ℝ) - (G.aux.src r s : ℕ)) = u r.1.2 - u r.1.1 := by
  simp [aux, dotProduct, mul_sub, Finset.sum_sub_distrib, Pi.single_apply]

-- Orthogonality to the auxiliary stoichiometric subspace: constant along every edge.
private lemma aux_orth_iff (u : V → ℝ) :
    (∀ v ∈ G.aux.stoichiometricSubspace, u ⬝ᵥ v = 0) ↔ ∀ e ∈ G.edges, u e.2 = u e.1 := by
  rw [ReactionNetwork.stoichiometricSubspace, ← Set.image_univ, forall_mem_span_image]
  constructor
  · intro h e he
    have := h ⟨e, he⟩ (Set.mem_univ _)
    rw [dotProduct_aux_reactionVector, sub_eq_zero] at this
    exact this
  · rintro h r -
    rw [dotProduct_aux_reactionVector, sub_eq_zero]
    exact h r.1 r.2

omit [Fintype V] [DecidableEq V] in
private lemma orth_iff (w : Fin n → ℝ) :
    (∀ v ∈ G.network.stoichiometricSubspace, w ⬝ᵥ v = 0) ↔
      ∀ e ∈ G.edges, w ⬝ᵥ (G.vertex e.2 - G.vertex e.1) = 0 := by
  rw [network_stoichiometricSubspace, forall_mem_span_image]
  simp only [Finset.mem_coe]

omit [Fintype V] [DecidableEq V] in
private lemma sum_filter_edges (P : V × V → Prop) [DecidablePred P] (g : V × V → ℝ) :
    ∑ r ∈ (Finset.univ : Finset G.edges).filter (fun r => P r.1), g r.1 =
      ∑ e ∈ G.edges.filter P, g e := by
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_coe_sort G.edges (fun e => if P e then g e else 0)

omit [Fintype V] in
private lemma single_eq_single_iff (a b : V) :
    (Pi.single a 1 : V → ℕ) = Pi.single b 1 ↔ a = b := by
  constructor
  · intro h
    by_contra hab
    have := congrFun h a
    simp [hab] at this
  · rintro rfl
    rfl

-- Complex balance of `G` at `x` is complex balance of the auxiliary network at `x^{yᵢ}`.
private lemma isComplexBalanced_aux_iff (κ : V × V → ℝ) (x : Fin n → ℝ) :
    G.aux.IsComplexBalanced (fun r => κ r.1) (G.mono x) ↔ G.IsComplexBalanced κ x := by
  have hsrc : ∀ v, ∑ r ∈ Finset.univ.filter (fun r : G.edges => G.aux.src r = Pi.single v 1),
      G.aux.rate (fun r => κ r.1) (G.mono x) r =
        ∑ e ∈ G.edges.filter (fun e => e.1 = v), κ e * ∏ k, x k ^ G.vertex e.1 k := by
    intro v
    simp only [aux_rate]
    rw [← sum_filter_edges (fun e => e.1 = v) (fun e => κ e * ∏ k, x k ^ G.vertex e.1 k)]
    refine Finset.sum_congr (Finset.filter_congr fun r _ => ?_) fun r _ => rfl
    exact single_eq_single_iff _ _
  have hprod : ∀ v, ∑ r ∈ Finset.univ.filter (fun r : G.edges => G.aux.prod r = Pi.single v 1),
      G.aux.rate (fun r => κ r.1) (G.mono x) r =
        ∑ e ∈ G.edges.filter (fun e => e.2 = v), κ e * ∏ k, x k ^ G.vertex e.1 k := by
    intro v
    simp only [aux_rate]
    rw [← sum_filter_edges (fun e => e.2 = v) (fun e => κ e * ∏ k, x k ^ G.vertex e.1 k)]
    refine Finset.sum_congr (Finset.filter_congr fun r _ => ?_) fun r _ => rfl
    exact single_eq_single_iff _ _
  constructor
  · intro h v
    have := h (Pi.single v 1)
    rwa [hsrc, hprod] at this
  · intro h z
    by_cases hz : ∃ v, Pi.single v 1 = z
    · obtain ⟨v, rfl⟩ := hz
      rw [hsrc, hprod]
      exact h v
    · push Not at hz
      have h1 : Finset.univ.filter (fun r : G.edges => G.aux.src r = z) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun r _ => hz r.1.1
      have h2 : Finset.univ.filter (fun r : G.edges => G.aux.prod r = z) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun r _ => hz r.1.2
      rw [h1, h2]

-- The complexes of the auxiliary network are unit vectors, so its steady states are exactly its
-- complex-balanced states.
private lemma aux_isComplexBalanced_iff (κ : V × V → ℝ) (c : V → ℝ) :
    G.aux.IsComplexBalanced (fun r => κ r.1) c ↔
      G.aux.massActionField (fun r => κ r.1) c = 0 := by
  refine ⟨G.aux.massActionField_eq_zero_of_isComplexBalanced, fun h z => ?_⟩
  by_cases hz : ∃ v, Pi.single v 1 = z
  · obtain ⟨v, rfl⟩ := hz
    have hv := congrFun h v
    rw [aux_massActionField] at hv
    simp only [Pi.zero_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one,
      mul_zero] at hv
    rw [← Finset.sum_filter, ← Finset.sum_filter, sub_eq_zero] at hv
    simp only [aux_rate]
    have hsrc : Finset.univ.filter (fun r : G.edges => G.aux.src r = Pi.single v 1) =
        Finset.univ.filter (fun r : G.edges => v = r.1.1) :=
      Finset.filter_congr fun r _ => (single_eq_single_iff _ _).trans eq_comm
    have hprod : Finset.univ.filter (fun r : G.edges => G.aux.prod r = Pi.single v 1) =
        Finset.univ.filter (fun r : G.edges => v = r.1.2) :=
      Finset.filter_congr fun r _ => (single_eq_single_iff _ _).trans eq_comm
    rw [hsrc, hprod]
    exact hv.symm
  · push Not at hz
    have h1 : Finset.univ.filter (fun r : G.edges => G.aux.src r = z) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun r _ => hz r.1.1
    have h2 : Finset.univ.filter (fun r : G.edges => G.aux.prod r = z) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun r _ => hz r.1.2
    rw [h1, h2]

variable (hκ : ∀ e ∈ G.edges, 0 < κ e) {xs : Fin n → ℝ} (hxs : ∀ k, 0 < xs k)
  (hcb : G.IsComplexBalanced κ xs)
include hκ hxs hcb

-- The auxiliary field vanishes at `x^{yᵢ}` exactly when `log z - log x*` is orthogonal to `S`.
private lemma aux_field_eq_zero_iff {z : Fin n → ℝ} (hz : ∀ k, 0 < z k) :
    G.aux.massActionField (fun r => κ r.1) (G.mono z) = 0 ↔
      ∀ v ∈ G.network.stoichiometricSubspace,
        (fun k => Real.log (z k) - Real.log (xs k)) ⬝ᵥ v = 0 := by
  have hk : ∀ r : G.edges, 0 < κ r.1 := fun r => hκ r.1 r.2
  have hcbaux := (isComplexBalanced_aux_iff κ xs).2 hcb
  have hset := Set.ext_iff.1 (G.aux.positiveEquilibria_eq hk (G.mono_pos hxs) hcbaux) (G.mono z)
  simp only [Set.mem_ofPred_eq] at hset
  have hmem : G.aux.massActionField (fun r => κ r.1) (G.mono z) = 0 ↔
      ∀ v ∈ G.aux.stoichiometricSubspace,
        (fun s => Real.log (G.mono z s) - Real.log (G.mono xs s)) ⬝ᵥ v = 0 :=
    ⟨fun h => (hset.1 ⟨G.mono_pos hz, h⟩).2, fun h => (hset.2 ⟨G.mono_pos hz, h⟩).2⟩
  rw [hmem, aux_orth_iff, orth_iff]
  refine forall₂_congr fun e _ => ?_
  simp only [log_mono G hz, log_mono G hxs]
  have hdot : (fun k => Real.log (z k) - Real.log (xs k)) ⬝ᵥ (G.vertex e.2 - G.vertex e.1) =
      ((∑ k, G.vertex e.2 k * Real.log (z k)) - ∑ k, G.vertex e.2 k * Real.log (xs k)) -
        ((∑ k, G.vertex e.1 k * Real.log (z k)) - ∑ k, G.vertex e.1 k * Real.log (xs k)) := by
    simp only [dotProduct, Pi.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hdot, sub_eq_zero]

private lemma field_eq_zero_iff_aux {z : Fin n → ℝ} (hz : ∀ k, 0 < z k) :
    G.field κ z = 0 ↔ G.aux.massActionField (fun r => κ r.1) (G.mono z) = 0 := by
  have hk : ∀ r : G.edges, 0 < κ r.1 := fun r => hκ r.1 r.2
  constructor
  · intro h
    have hr := G.helmholtzRate_aux hz hxs κ
    rw [h, zero_dotProduct] at hr
    exact (G.aux.helmholtzRate_eq_zero_iff hk (G.mono_pos hxs)
      ((isComplexBalanced_aux_iff κ xs).2 hcb) (G.mono_pos hz)).1 hr
  · intro h
    rw [← sum_aux_smul_vertex, h]
    simp

omit [Fintype V] in
/-- The positive steady states: `f(z) = 0` exactly when `log z - log x*` is orthogonal to `S`. -/
private lemma field_eq_zero_iff [Finite V] {z : Fin n → ℝ} (hz : ∀ k, 0 < z k) :
    G.field κ z = 0 ↔
      ∀ v ∈ G.network.stoichiometricSubspace,
        (fun k => Real.log (z k) - Real.log (xs k)) ⬝ᵥ v = 0 := by
  have := Fintype.ofFinite V
  exact (field_eq_zero_iff_aux hκ hxs hcb hz).trans (aux_field_eq_zero_iff hκ hxs hcb hz)

omit [Fintype V] in
private lemma isComplexBalanced_of_field_eq_zero [Finite V] {z : Fin n → ℝ} (hz : ∀ k, 0 < z k)
    (hf : G.field κ z = 0) : G.IsComplexBalanced κ z := by
  have := Fintype.ofFinite V
  have hk : ∀ r : G.edges, 0 < κ r.1 := fun r => hκ r.1 r.2
  exact (isComplexBalanced_aux_iff κ z).1
    (G.aux.isComplexBalanced_of_massActionField_eq_zero hk (G.mono_pos hxs)
      ((isComplexBalanced_aux_iff κ xs).2 hcb) (G.mono_pos hz)
      ((field_eq_zero_iff_aux hκ hxs hcb hz).1 hf))

omit [Fintype V] in
-- **The Lyapunov inequality** `f(x) · (log x - log x*) ≤ 0`, with equality only at steady states.
private lemma field_dotProduct_nonpos [Finite V] {x : Fin n → ℝ} (hx : ∀ k, 0 < x k) :
    G.field κ x ⬝ᵥ (fun k => Real.log (x k) - Real.log (xs k)) ≤ 0 := by
  have := Fintype.ofFinite V
  have hk : ∀ r : G.edges, 0 < κ r.1 := fun r => hκ r.1 r.2
  rw [← G.helmholtzRate_aux hx hxs κ]
  exact G.aux.helmholtzRate_nonpos hk (G.mono_pos hxs) ((isComplexBalanced_aux_iff κ xs).2 hcb)
    (G.mono_pos hx)

omit [Fintype V] in
private lemma field_dotProduct_eq_zero_iff [Finite V] {x : Fin n → ℝ} (hx : ∀ k, 0 < x k) :
    G.field κ x ⬝ᵥ (fun k => Real.log (x k) - Real.log (xs k)) = 0 ↔ G.field κ x = 0 := by
  have := Fintype.ofFinite V
  have hk : ∀ r : G.edges, 0 < κ r.1 := fun r => hκ r.1 r.2
  rw [← G.helmholtzRate_aux hx hxs κ, G.aux.helmholtzRate_eq_zero_iff hk (G.mono_pos hxs)
    ((isComplexBalanced_aux_iff κ xs).2 hcb) (G.mono_pos hx), field_eq_zero_iff_aux hκ hxs hcb hx]

end SteadyStates

/-! ### Dynamics in logarithmic coordinates -/

section Dynamics

variable {G : EGraph n V} {κ : V × V → ℝ}

variable (G) in
/-- The scaled field in the coordinates `ξ = log x`: `ξ ↦ d * f(exp ξ)`. -/
private noncomputable def xiField (κ : V × V → ℝ) (d ξ : Fin n → ℝ) : Fin n → ℝ :=
  fun k => d k * G.field κ (fun j => Real.exp (ξ j)) k

omit [Fintype V] [DecidableEq V] in
private lemma field_exp (κ : V × V → ℝ) (ξ : Fin n → ℝ) :
    G.field κ (fun j => Real.exp (ξ j)) =
      ∑ e ∈ G.edges, (κ e * Real.exp (∑ k, G.vertex e.1 k * ξ k)) •
        (G.vertex e.2 - G.vertex e.1) := by
  rw [field_eq_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 2
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]

omit [Fintype V] [DecidableEq V] in
private lemma contDiff_xiField (κ : V × V → ℝ) (d : Fin n → ℝ) :
    ContDiff ℝ 1 (G.xiField κ d) := by
  have h : G.xiField κ d = fun ξ k => d k * ∑ e ∈ G.edges,
      κ e * Real.exp (∑ j, G.vertex e.1 j * ξ j) * (G.vertex e.2 k - G.vertex e.1 k) := by
    funext ξ k
    simp only [xiField, field_exp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  rw [h]
  exact contDiff_pi.2 fun k => by fun_prop

omit [Fintype V] [DecidableEq V] in
private lemma field_mem (κ : V × V → ℝ) (x : Fin n → ℝ) :
    G.field κ x ∈ G.network.stoichiometricSubspace := by
  rw [field_eq_sum, network_stoichiometricSubspace]
  exact Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, he, rfl⟩)

omit [Fintype V] [DecidableEq V] in
private lemma xiField_mem (κ : V × V → ℝ) (d ξ : Fin n → ℝ) :
    G.xiField κ d ξ ∈ G.network.stoichiometricSubspace.map (LinearMap.mulLeft ℝ d) :=
  ⟨_, field_mem κ _, rfl⟩

omit [Fintype V] [DecidableEq V] in
-- Solutions in logarithmic coordinates stay in their translate of `D S`.
private lemma sub_mem_of_solution {d : Fin n → ℝ} {ξ : ℝ → Fin n → ℝ}
    (hξ : ∀ t, 0 ≤ t → HasDerivAt ξ (G.xiField κ d (ξ t)) t) {t : ℝ} (ht : 0 ≤ t) :
    ξ t - ξ 0 ∈ G.network.stoichiometricSubspace.map (LinearMap.mulLeft ℝ d) := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro ℓ hℓ
  rw [Submodule.mem_dualAnnihilator] at hℓ
  set L := LinearMap.toContinuousLinearMap ℓ with hL
  have hd : ∀ s, 0 ≤ s → HasDerivAt (fun s => ℓ (ξ s)) (ℓ (G.xiField κ d (ξ s))) s := by
    intro s hs
    exact L.hasFDerivAt.comp_hasDerivAt s (hξ s hs)
  have hc := constant_of_has_deriv_right_zero (f := fun s => ℓ (ξ s)) (a := 0) (b := t)
    (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => by
      have := (hd s hs.1).hasDerivWithinAt (s := Set.Ici s)
      rwa [hℓ _ (xiField_mem κ d (ξ s))] at this) t ⟨ht, le_rfl⟩
  rw [map_sub, hc, sub_self]

/-- The Lyapunov function `∑ₖ (ξₖ - ζₖ)² / dₖ`. -/
private noncomputable def lyap (d ζ ξ : Fin n → ℝ) : ℝ := ∑ k, (ξ k - ζ k) ^ 2 / d k

/-- Its derivative at `ξ`. -/
private noncomputable def lyapDeriv (d ζ ξ : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ k, (2 * (ξ k - ζ k) / d k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k

private lemma lyapDeriv_apply (d ζ ξ v : Fin n → ℝ) :
    lyapDeriv d ζ ξ v = ∑ k, 2 * (ξ k - ζ k) / d k * v k := by
  simp [lyapDeriv]

private lemma hasFDerivAt_lyap (d ζ ξ : Fin n → ℝ) :
    HasFDerivAt (lyap d ζ) (lyapDeriv d ζ ξ) ξ := by
  have h : ∀ k, HasFDerivAt (fun η : Fin n → ℝ => (η k - ζ k) ^ 2 / d k)
      ((2 * (ξ k - ζ k) / d k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k)
        ξ := by
    intro k
    have hk := (((hasFDerivAt_apply (𝕜 := ℝ) k ξ).sub_const (ζ k)).pow 2).const_mul (1 / d k)
    convert hk using 1
    · funext η
      ring
    · ext v
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul]
      simp
      ring
  have := HasFDerivAt.sum (u := Finset.univ) fun k _ => h k
  have heq : (∑ k, fun η : Fin n → ℝ => (η k - ζ k) ^ 2 / d k) = lyap d ζ := by
    funext η
    simp [lyap, Finset.sum_apply]
  rw [heq] at this
  exact this

omit [Fintype V] [DecidableEq V] in
private lemma lyapDeriv_xiField {d : Fin n → ℝ} (hd : ∀ k, 0 < d k) (ζ ξ : Fin n → ℝ) :
    lyapDeriv d ζ ξ (G.xiField κ d ξ) =
      2 * (G.field κ (fun j => Real.exp (ξ j)) ⬝ᵥ fun k => ξ k - ζ k) := by
  rw [lyapDeriv_apply, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [xiField]
  field_simp [(hd k).ne']

private lemma lyap_nonneg_term {d : Fin n → ℝ} (hd : ∀ k, 0 < d k) (ζ ξ : Fin n → ℝ) (k : Fin n) :
    (ξ k - ζ k) ^ 2 ≤ (∑ j, d j) * lyap d ζ ξ := by
  have hterm : (ξ k - ζ k) ^ 2 / d k ≤ lyap d ζ ξ :=
    Finset.single_le_sum (f := fun j => (ξ j - ζ j) ^ 2 / d j)
      (fun j _ => div_nonneg (sq_nonneg _) (hd j).le) (Finset.mem_univ k)
  have hdk : d k ≤ ∑ j, d j :=
    Finset.single_le_sum (fun j _ => (hd j).le) (Finset.mem_univ k)
  have hL : 0 ≤ lyap d ζ ξ :=
    Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hd j).le
  calc (ξ k - ζ k) ^ 2 = d k * ((ξ k - ζ k) ^ 2 / d k) := by field_simp [(hd k).ne']
    _ ≤ d k * lyap d ζ ξ := mul_le_mul_of_nonneg_left hterm (hd k).le
    _ ≤ (∑ j, d j) * lyap d ζ ξ := mul_le_mul_of_nonneg_right hdk hL

-- Sublevel sets of the Lyapunov function are bounded.
private lemma dist_le_of_lyap_le {d : Fin n → ℝ} (hd : ∀ k, 0 < d k) (ζ ξ : Fin n → ℝ) {C : ℝ}
    (hC : lyap d ζ ξ ≤ C) : dist ξ ζ ≤ Real.sqrt ((∑ j, d j) * C) := by
  refine (dist_pi_le_iff (Real.sqrt_nonneg _)).2 fun k => ?_
  rw [Real.dist_eq]
  refine Real.abs_le_sqrt ?_
  have hD : 0 ≤ ∑ j, d j := Finset.sum_nonneg fun j _ => (hd j).le
  exact (lyap_nonneg_term hd ζ ξ k).trans (mul_le_mul_of_nonneg_left hC hD)

private lemma isCompact_lyap_le {d : Fin n → ℝ} (hd : ∀ k, 0 < d k) (ζ : Fin n → ℝ) (C : ℝ) :
    IsCompact {ξ | lyap d ζ ξ ≤ C} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (by unfold lyap; fun_prop) continuous_const) ?_
  exact (Metric.isBounded_closedBall (x := ζ) (r := Real.sqrt ((∑ j, d j) * C))).subset
    fun ξ hξ => Metric.mem_closedBall.2 (dist_le_of_lyap_le hd ζ ξ hξ)

variable (hκ : ∀ e ∈ G.edges, 0 < κ e)
include hκ

omit [Fintype V] in
-- Along a solution on an interval containing `0`, the Lyapunov function relative to a positive
-- complex-balanced state does not increase.
private lemma lyap_le_of_solution [Finite V] {d : Fin n → ℝ} (hd : ∀ k, 0 < d k) {z : Fin n → ℝ}
    (hz : ∀ k, 0 < z k) (hcbz : G.IsComplexBalanced κ z) {I : Set ℝ} (hI : I.OrdConnected)
    (h0 : (0 : ℝ) ∈ I) {ξ : ℝ → Fin n → ℝ} (hξ : ∀ t ∈ I, HasDerivAt ξ (G.xiField κ d (ξ t)) t)
    {t : ℝ} (htI : t ∈ I) (ht : 0 ≤ t) :
    lyap d (fun k => Real.log (z k)) (ξ t) ≤ lyap d (fun k => Real.log (z k)) (ξ 0) := by
  have := Fintype.ofFinite V
  have hsub : Set.Icc 0 t ⊆ I := hI.out h0 htI
  have hanti : AntitoneOn (fun s => lyap d (fun k => Real.log (z k)) (ξ s)) (Set.Icc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (f' := fun s => lyapDeriv d (fun k => Real.log (z k)) (ξ s) (G.xiField κ d (ξ s)))
      (fun s hs => ((hasFDerivAt_lyap d _ (ξ s)).comp_hasDerivAt s
        (hξ s (hsub hs))).continuousAt.continuousWithinAt)
      (fun s hs => ((hasFDerivAt_lyap d _ (ξ s)).comp_hasDerivAt s
        (hξ s (hsub (interior_subset hs)))).hasDerivWithinAt) fun s _ => ?_
    rw [lyapDeriv_xiField hd]
    have hpos : ∀ k, 0 < Real.exp (ξ s k) := fun k => Real.exp_pos _
    have := field_dotProduct_nonpos hκ hz hcbz hpos
    simp only [Real.log_exp] at this
    linarith
  exact hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht

omit [Fintype V] in
-- Global solutions in logarithmic coordinates.
private lemma exists_solution [Finite V] {xs : Fin n → ℝ} (hxs : ∀ k, 0 < xs k)
    (hcb : G.IsComplexBalanced κ xs) {d : Fin n → ℝ} (hd : ∀ k, 0 < d k) (ξ₀ : Fin n → ℝ) :
    ∃ ξ : ℝ → Fin n → ℝ, ξ 0 = ξ₀ ∧ ∀ t, 0 ≤ t → HasDerivAt ξ (G.xiField κ d (ξ t)) t := by
  have := Fintype.ofFinite V
  have hloc : LocallyLipschitz (G.xiField κ d) := (contDiff_xiField κ d).locallyLipschitz
  obtain ⟨I, ξ, hξ₀, -, h0I, hIcc, hξ, hexit⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact
      Set.univ (fun p : ℝ × (Fin n → ℝ) => G.xiField κ d p.2) 0 ξ₀ isOpen_univ trivial
      ((contDiff_xiField κ d).continuous.comp continuous_snd).continuousOn
      (fun p _ => by
        obtain ⟨L, N, hN, hL⟩ := hloc p.2
        exact ⟨L, Set.univ ×ˢ N, prod_mem_nhds Filter.univ_mem hN,
          fun _ u v hu hv => hL.dist_le_mul u hu.1.2 v hv.1.2⟩)
  have hI : I.OrdConnected := ⟨hIcc⟩
  have hd' : ∀ t ∈ I, HasDerivAt ξ (G.xiField κ d (ξ t)) t := fun t ht => (hξ t ht).2
  set ζ : Fin n → ℝ := fun k => Real.log (xs k) with hζ
  have hunb : ¬ BddAbove I := by
    rintro ⟨b, hb⟩
    let K : Set (ℝ × (Fin n → ℝ)) := Set.Icc 0 b ×ˢ {η | lyap d ζ η ≤ lyap d ζ ξ₀}
    obtain ⟨c, hc, hcExit⟩ := (hexit K (isCompact_Icc.prod (isCompact_lyap_le hd ζ _))
      (Set.subset_univ _)).1
    let t := max c 0
    have ht : t ∈ I := by
      rcases le_total c 0 with h | h
      · simpa only [t, max_eq_right h] using h0I
      · simpa only [t, max_eq_left h] using hc
    have ht0 : 0 ≤ t := le_max_right _ _
    refine hcExit t ht (le_max_left _ _) ⟨⟨ht0, hb ht⟩, ?_⟩
    have := lyap_le_of_solution hκ hd hxs hcb hI h0I hd' ht ht0
    rwa [hξ₀] at this
  have hsub : Set.Ici 0 ⊆ I := by
    rw [not_bddAbove_iff] at hunb
    intro t ht
    obtain ⟨s, hs, hts⟩ := hunb t
    exact hIcc 0 h0I s hs ⟨ht, hts.le⟩
  exact ⟨ξ, hξ₀, fun t ht => hd' t (hsub ht)⟩

/-! ### One steady state in each invariant set -/

omit [Fintype V] [DecidableEq V] hκ in
-- For a positive vector `d` and a subspace `S`, each translate `ξ₀ + D S` meets `ξ* + S⊥` in
-- exactly one point.
private lemma existsUnique_scaled {d : Fin n → ℝ} (hd : ∀ k, 0 < d k)
    (S : Submodule ℝ (Fin n → ℝ)) (ξ₀ ξs : Fin n → ℝ) :
    ∃! ζ : Fin n → ℝ, ζ - ξ₀ ∈ S.map (LinearMap.mulLeft ℝ d) ∧ ∀ v ∈ S, (ζ - ξs) ⬝ᵥ v = 0 := by
  -- the positive definite form `(s, w) ↦ (d s) · w` on `S`
  have hpos : ∀ s : Fin n → ℝ, (d * s) ⬝ᵥ s = 0 → s = 0 := by
    intro s hs
    have hterm : ∀ k ∈ Finset.univ, 0 ≤ (d * s) k * s k := fun k _ => by
      simp only [Pi.mul_apply]
      nlinarith [hd k, sq_nonneg (s k)]
    have := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hs
    funext k
    have hk := this k (Finset.mem_univ k)
    simp only [Pi.mul_apply] at hk
    have : d k * s k ^ 2 = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left (hd k).ne'
    simpa using this
  let T : S →ₗ[ℝ] Module.Dual ℝ S :=
    LinearMap.mk₂ ℝ (fun s w => (d * (s : Fin n → ℝ)) ⬝ᵥ (w : Fin n → ℝ))
      (fun s₁ s₂ w => by simp [mul_add, add_dotProduct])
      (fun c s w => by simp [smul_dotProduct])
      (fun s w₁ w₂ => by simp [dotProduct_add])
      (fun c s w => by simp [dotProduct_smul])
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro s hs
    rw [LinearMap.mem_ker] at hs
    have := LinearMap.congr_fun hs s
    simp only [T, LinearMap.mk₂_apply, LinearMap.zero_apply] at this
    rw [Submodule.mem_bot]
    exact Subtype.ext (hpos _ this)
  have hsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq).symm).1
      hT
  let b : Module.Dual ℝ S :=
    { toFun := fun w => (ξs - ξ₀) ⬝ᵥ (w : Fin n → ℝ)
      map_add' := fun w₁ w₂ => by simp [dotProduct_add]
      map_smul' := fun c w => by simp [dotProduct_smul] }
  obtain ⟨s, hs⟩ := hsurj b
  have hsw : ∀ w : S, (d * (s : Fin n → ℝ)) ⬝ᵥ (w : Fin n → ℝ) = (ξs - ξ₀) ⬝ᵥ (w : Fin n → ℝ) :=
    fun w => LinearMap.congr_fun hs w
  refine ⟨ξ₀ + d * (s : Fin n → ℝ), ⟨?_, fun v hv => ?_⟩, ?_⟩
  · rw [add_sub_cancel_left]
    exact ⟨s, s.2, rfl⟩
  · have := hsw ⟨v, hv⟩
    simp only at this
    rw [show ξ₀ + d * (s : Fin n → ℝ) - ξs = d * (s : Fin n → ℝ) - (ξs - ξ₀) by abel,
      sub_dotProduct, this, sub_self]
  · rintro ζ ⟨⟨u, hu, hζu⟩, hζ⟩
    simp only [LinearMap.mulLeft_apply] at hζu
    have hζ' : ζ = d * u + ξ₀ := by rw [hζu]; abel
    -- `ζ - (ξ₀ + d s) = d (u - s)` is orthogonal to `S`
    have hdiff : (d * (u - (s : Fin n → ℝ))) ⬝ᵥ (u - (s : Fin n → ℝ)) = 0 := by
      have h1 := hζ (u - s) (S.sub_mem hu s.2)
      have h2 := hsw ⟨u - s, S.sub_mem hu s.2⟩
      simp only at h2
      have e : ζ - ξs = d * (u - (s : Fin n → ℝ)) + (d * (s : Fin n → ℝ) - (ξs - ξ₀)) := by
        rw [hζ']
        ring
      rw [e, add_dotProduct, sub_dotProduct, h2, sub_self, add_zero] at h1
      exact h1
    have hus := hpos _ hdiff
    rw [sub_eq_zero] at hus
    rw [hζ', hus]
    abel

/-! ### Convergence -/

omit [Fintype V] [DecidableEq V] hκ in
private lemma isClosed_class (S : Submodule ℝ (Fin n → ℝ)) (ξ₀ : Fin n → ℝ) :
    IsClosed {η : Fin n → ℝ | η - ξ₀ ∈ S} :=
  (Submodule.isClosed_of_finiteDimensional S).preimage (continuous_id.sub continuous_const)

omit [Fintype V] in
-- Every solution in logarithmic coordinates converges to the steady state of its translate of
-- `D S` (LaSalle's invariance principle with the Lyapunov function `lyap`).
private lemma tendsto_of_solution [Finite V] {xs : Fin n → ℝ} (hxs : ∀ k, 0 < xs k)
    (hcb : G.IsComplexBalanced κ xs) {d : Fin n → ℝ} (hd : ∀ k, 0 < d k)
    {ξ : ℝ → Fin n → ℝ} (hξ : ∀ t, 0 ≤ t → HasDerivAt ξ (G.xiField κ d (ξ t)) t)
    {ζ : Fin n → ℝ} (hζ₁ : ζ - ξ 0 ∈ G.network.stoichiometricSubspace.map (LinearMap.mulLeft ℝ d))
    (hζ₂ : ∀ v ∈ G.network.stoichiometricSubspace, (ζ - fun k => Real.log (xs k)) ⬝ᵥ v = 0) :
    Tendsto ξ atTop (𝓝 ζ) := by
  have := Fintype.ofFinite V
  set DS := G.network.stoichiometricSubspace.map (LinearMap.mulLeft ℝ d) with hDS
  set z : Fin n → ℝ := fun k => Real.exp (ζ k) with hzdef
  have hz : ∀ k, 0 < z k := fun k => Real.exp_pos _
  have hlogzk : ∀ k, Real.log (z k) = ζ k := fun k => Real.log_exp _
  have hlogz : (fun k => Real.log (z k)) = ζ := funext hlogzk
  -- `z` is a steady state, hence complex balanced
  have hfz : G.field κ z = 0 := by
    rw [field_eq_zero_iff hκ hxs hcb hz]
    intro v hv
    have := hζ₂ v hv
    convert this using 2
    funext k
    simp [hzdef, Real.log_exp]
  have hcbz := isComplexBalanced_of_field_eq_zero hκ hxs hcb hz hfz
  -- the compact set `K`
  set C := lyap d ζ (ξ 0) with hC
  set K : Set (Fin n → ℝ) := {η | η - ξ 0 ∈ DS} ∩ {η | lyap d ζ η ≤ C} with hK
  have hKc : IsCompact K :=
    (isCompact_lyap_le hd ζ C).inter_left (isClosed_class DS (ξ 0))
  -- solutions stay in `K`
  have hstay : ∀ φ : ℝ → Fin n → ℝ, φ 0 ∈ K →
      (∀ t, 0 ≤ t → HasDerivAt φ (G.xiField κ d (φ t)) t) → ∀ t, 0 ≤ t → φ t ∈ K := by
    intro φ hφ0 hφ t ht
    refine ⟨?_, ?_⟩
    · have h1 := sub_mem_of_solution hφ ht
      have : φ t - ξ 0 = (φ t - φ 0) + (φ 0 - ξ 0) := by abel
      rw [Set.mem_ofPred_eq, this]
      exact DS.add_mem h1 hφ0.1
    · have := lyap_le_of_solution hκ hd hz hcbz Set.ordConnected_Ici Set.self_mem_Ici
        (fun s hs => hφ s hs) (Set.mem_Ici.2 ht) ht
      rw [hlogz] at this
      exact this.trans hφ0.2
  have hξK : ∀ t, 0 ≤ t → ξ t ∈ K :=
    hstay ξ ⟨by simp, show lyap d ζ (ξ 0) ≤ C from le_rfl⟩ hξ
  -- Lipschitz on a ball containing `K`
  obtain ⟨L, hL⟩ := (contDiff_xiField κ d).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall ζ (Real.sqrt ((∑ j, d j) * C))) (isCompact_closedBall _ _)
  have hKball : K ⊆ Metric.closedBall ζ (Real.sqrt ((∑ j, d j) * C)) :=
    fun η hη => Metric.mem_closedBall.2 (dist_le_of_lyap_le hd ζ η hη.2)
  refine MathlibExt.Analysis.ODE.tendsto_of_lasalle hKc (hL.mono hKball) ?_
    (fun t ht => (hξ t ht).hasDerivWithinAt) hξK
    (fun η _ => hasFDerivAt_lyap d ζ η) (fun η _ => ?_) ?_
  · -- forward invariance of `K`
    intro η hη
    obtain ⟨φ, hφ0, hφ⟩ := exists_solution hκ hxs hcb hd η
    exact ⟨φ, fun t ht => (hφ t ht).hasDerivWithinAt, hφ0,
      hstay φ (by rw [hφ0]; exact hη) hφ⟩
  · rw [lyapDeriv_xiField hd]
    have := field_dotProduct_nonpos hκ hz hcbz (fun k => Real.exp_pos (η k))
    simp only [Real.log_exp, hlogzk] at this
    linarith
  · -- the only point of `K` where the Lyapunov function is stationary is `ζ`
    refine (MathlibExt.Analysis.ODE.largestForwardInvariantSubset_subset).trans ?_
    rintro η ⟨hηK, hη0⟩
    rw [lyapDeriv_xiField hd, mul_eq_zero, or_iff_right two_ne_zero] at hη0
    have hpos : ∀ k, 0 < Real.exp (η k) := fun k => Real.exp_pos _
    have hη0' : G.field κ (fun k => Real.exp (η k)) ⬝ᵥ
        (fun k => Real.log (Real.exp (η k)) - Real.log (z k)) = 0 := by
      simp only [Real.log_exp, hlogzk]
      exact hη0
    have hfη := (field_dotProduct_eq_zero_iff hκ hz hcbz hpos).1 hη0'
    have horth := (field_eq_zero_iff hκ hxs hcb hpos).1 hfη
    simp only [Real.log_exp] at horth
    obtain ⟨ζ', -, huniq⟩ := existsUnique_scaled hd G.network.stoichiometricSubspace (ξ 0)
      (fun k => Real.log (xs k))
    have h1 := huniq η ⟨hηK.1, horth⟩
    have h2 := huniq ζ ⟨hζ₁, hζ₂⟩
    rw [Set.mem_singleton_iff, h1, h2]

/-! ### Back to the positive orthant -/

omit [Fintype V] [DecidableEq V] hκ in
-- A positive solution of `dx/dt = D diag(x) f(x)` gives a solution in logarithmic coordinates.
private lemma log_solution {d : Fin n → ℝ} {x : ℝ → Fin n → ℝ}
    (hx : ∀ t, 0 ≤ t → (∀ k, 0 < x t k) ∧ HasDerivAt x (G.glvField κ d (x t)) t) :
    ∀ t, 0 ≤ t → HasDerivAt (fun s k => Real.log (x s k))
      (G.xiField κ d (fun k => Real.log (x t k))) t := by
  intro t ht
  obtain ⟨hpos, hd⟩ := hx t ht
  have hexp : (fun j => Real.exp (Real.log (x t j))) = x t :=
    funext fun j => Real.exp_log (hpos j)
  refine hasDerivAt_pi.2 fun k => ?_
  have := (hasDerivAt_pi.1 hd k).log (hpos k).ne'
  convert this using 1
  simp only [xiField, glvField_apply, hexp]
  field_simp [(hpos k).ne']

omit [Fintype V] [DecidableEq V] hκ in
-- A solution in logarithmic coordinates gives a positive solution of `dx/dt = D diag(x) f(x)`.
private lemma exp_solution {d : Fin n → ℝ} {ξ : ℝ → Fin n → ℝ}
    (hξ : ∀ t, 0 ≤ t → HasDerivAt ξ (G.xiField κ d (ξ t)) t) :
    ∀ t, 0 ≤ t → (∀ k, 0 < Real.exp (ξ t k)) ∧
      HasDerivAt (fun s k => Real.exp (ξ s k)) (G.glvField κ d (fun k => Real.exp (ξ t k))) t := by
  intro t ht
  refine ⟨fun k => Real.exp_pos _, hasDerivAt_pi.2 fun k => ?_⟩
  have := (hasDerivAt_pi.1 (hξ t ht) k).exp
  convert this using 1
  simp only [glvField_apply, xiField]
  ring

omit [Fintype V] in
-- Every positive complex-balanced state is stable: the Lyapunov function relative to it does not
-- increase along positive solutions, and it is small near the state.
private lemma lyapunov_stable [Finite V] {d : Fin n → ℝ} (hd : ∀ k, 0 < d k) {z : Fin n → ℝ}
    (hz : ∀ k, 0 < z k) (hcbz : G.IsComplexBalanced κ z) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin n → ℝ,
      (∀ t, 0 ≤ t → (∀ k, 0 < x t k) ∧ HasDerivAt x (G.glvField κ d (x t)) t) →
      dist (x 0) z < δ → ∀ t, 0 ≤ t → dist (x t) z < ε := by
  intro ε hε
  set ζ : Fin n → ℝ := fun k => Real.log (z k) with hζ
  set D : ℝ := ∑ j, d j with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun j _ => (hd j).le
  -- `exp` is continuous at `ζ`
  have hE : ContinuousAt (fun ξ : Fin n → ℝ => fun k => Real.exp (ξ k)) ζ :=
    (continuous_pi fun k => Real.continuous_exp.comp (continuous_apply k)).continuousAt
  have hEζ : (fun k => Real.exp (ζ k)) = z := funext fun k => Real.exp_log (hz k)
  obtain ⟨η, hη, hηE⟩ := Metric.continuousAt_iff.1 hE ε hε
  -- the Lyapunov function of `log x` is continuous at `z`, where it vanishes
  have hF : ContinuousAt (fun x : Fin n → ℝ => lyap d ζ (fun k => Real.log (x k))) z := by
    unfold lyap ContinuousAt
    refine tendsto_finsetSum _ fun k _ => ?_
    have hk : ContinuousAt (fun x : Fin n → ℝ => (Real.log (x k) - ζ k) ^ 2 / d k) z :=
      (((ContinuousAt.log (f := fun x : Fin n → ℝ => x k) (a := z)
        (continuous_apply k).continuousAt (hz k).ne').sub continuousAt_const).pow 2).div_const
        (d k)
    exact hk
  have hFz : lyap d ζ (fun k => Real.log (z k)) = 0 := by simp [lyap, hζ]
  have hρ : 0 < η ^ 2 / (D + 1) := by positivity
  obtain ⟨δ, hδ, hδF⟩ := Metric.continuousAt_iff.1 hF _ hρ
  refine ⟨δ, hδ, fun x hx hx0 t ht => ?_⟩
  have hL0 : lyap d ζ (fun k => Real.log (x 0 k)) < η ^ 2 / (D + 1) := by
    have := hδF hx0
    rw [hFz, Real.dist_eq, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  have hle := lyap_le_of_solution hκ hd hz hcbz Set.ordConnected_Ici Set.self_mem_Ici
    (fun s hs => log_solution hx s hs) (Set.mem_Ici.2 ht) ht
  have hdist := dist_le_of_lyap_le hd ζ (fun k => Real.log (x t k)) (hle.trans hL0.le)
  have hsqrt : Real.sqrt (D * (η ^ 2 / (D + 1))) < η := by
    rw [Real.sqrt_lt' hη, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg η, hη]
  have h2 := hηE (lt_of_le_of_lt hdist hsqrt)
  have hex : (fun k => Real.exp (Real.log (x t k))) = x t :=
    funext fun k => Real.exp_log ((hx t ht).1 k)
  simp only [hex, hEζ] at h2
  exact h2


end Dynamics

end EGraph

/-! ### The polyexponential form -/

omit [Fintype V] [DecidableEq V] in
open EGraph in
/-- **The polyexponential form of a generalized Lotka–Volterra system.** Let `G` be an E-graph
with vertex positions $y_i$, $\kappa$ edge weights, $d \in \mathbb{R}^n$,
$\xi : \mathbb{R} \to \mathbb{R}^n$ and $t \in \mathbb{R}$. The curve $x(s) = e^{\xi(s)}$ (taken
coordinatewise) satisfies $dx/dt = D \operatorname{diag}(x) f_{(G,\kappa)}(x)$ at $t$, with
$D = \operatorname{diag}(d)$ and $f_{(G,\kappa)}$ the mass-action field of `G.network`, exactly
when $\xi$ satisfies the polyexponential system
$d\xi/dt = D \sum_{(i, j) \in E} \kappa_{ij} e^{\langle y_i, \xi \rangle} (y_j - y_i)$ at $t$.

Source's version: for positive weights, the system on the positive orthant is equivalent through
$\xi = \log x$ to the polyexponential system (Definition 3.1 and Remark 3.2, with $d = 1$), and the
scaled system with a positive diagonal $D$ to the scaled polyexponential system (proof of
Theorem 4.9, item 1). The statement for any real weights and any $d$, at each time $t$, is
derived here.

Source: D. Rojas La Luz, P. Y. Yu and G. Craciun, *Generalized Lotka–Volterra systems and complex
balanced polyexponential systems*, SIAM Journal on Applied Mathematics 86 (2026) 371–388;
numbering of arXiv:2412.13367 (the version read), Definition 3.1 and Remark 3.2 (the change of
variables $\xi = \log x$) for $d = 1$, and the proof of Theorem 4.9, item 1, for the scaled
system. -/
theorem hasDerivAt_exp_iff_polyexponential (G : EGraph n V) (κ : V × V → ℝ) (d : Fin n → ℝ)
    (ξ : ℝ → Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s k => Real.exp (ξ s k)) (G.glvField κ d (fun k => Real.exp (ξ t k))) t ↔
      HasDerivAt ξ (fun k => d k * ∑ e ∈ G.edges,
        κ e * Real.exp (∑ j, G.vertex e.1 j * ξ t j) * (G.vertex e.2 k - G.vertex e.1 k)) t := by
  have hf : ∀ k, G.glvField κ d (fun k => Real.exp (ξ t k)) k = Real.exp (ξ t k) * (d k *
      ∑ e ∈ G.edges, κ e * Real.exp (∑ j, G.vertex e.1 j * ξ t j) *
        (G.vertex e.2 k - G.vertex e.1 k)) := by
    intro k
    rw [glvField_apply, field_exp]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    ring
  constructor
  · intro h
    refine hasDerivAt_pi.2 fun k => ?_
    have hk := (hasDerivAt_pi.1 h k).log (Real.exp_pos _).ne'
    have hfun : (fun s => Real.log (Real.exp (ξ s k))) = fun s => ξ s k :=
      funext fun s => Real.log_exp _
    rw [hfun, hf k, mul_div_cancel_left₀ _ (Real.exp_pos _).ne'] at hk
    exact hk
  · intro h
    refine hasDerivAt_pi.2 fun k => ?_
    rw [hf k]
    exact (hasDerivAt_pi.1 h k).exp

/-! ### The theorems -/

omit [Fintype V] in
open EGraph in
/-- **Global stability of complex-balanced generalized Lotka–Volterra systems.** Let `G` be an
E-graph in $\mathbb{R}^n$ with finitely many vertices, vertex positions $y_i$ and edge weights
$\kappa_{ij} > 0$ on its edges, let $S$ be the stoichiometric subspace of `G.network` (the span of
the edge vectors $y_j - y_i$), and suppose that the generalized Lotka–Volterra system
$dx/dt = \operatorname{diag}(x) f_{(G,\kappa)}(x)$, with $f_{(G,\kappa)}$ the mass-action field
of `G.network`, has a positive complex-balanced state $x^*$. Write $\log x$ for the vector
$(\log x_k)_k$, $S^\perp$ for the vectors orthogonal to $S$ (for the dot product) and, for a
positive vector $d$, $D S$ for the set of vectors $(d_k s_k)_k$ with $s \in S$.

1. A positive state $z$ is a steady state ($\operatorname{diag}(z) f(z) = 0$) exactly when
   $\log z - \log x^* \in S^\perp$.
2. Every positive steady state $z$ is complex balanced and stable: for every $\varepsilon > 0$
   there is $\delta > 0$ such that every positive solution on $[0, \infty)$ that starts within
   $\delta$ of $z$ stays within $\varepsilon$ of $z$.
3. For every positive $x_0$, the compatibility manifold of $x_0$, the positive $x$ with
   $\log x - \log x_0 \in S$, contains exactly one positive steady state $z$; there is a positive
   solution on $[0, \infty)$ from $x_0$, and every positive solution on $[0, \infty)$ from $x_0$
   tends to $z$.
4. For every positive vector $d$, the scaled system
   $dx/dt = D \operatorname{diag}(x) f_{(G,\kappa)}(x)$, $D = \operatorname{diag}(d)$, has the
   same positive steady states, and each of them is stable for it, as in item 2. For every
   positive $x_0$, the set of positive $x$ with $\log x - \log x_0 \in D S$ contains exactly one
   positive steady state $z$; there is a positive solution of the scaled system on $[0, \infty)$
   from $x_0$, and every positive solution on $[0, \infty)$ from $x_0$ stays in that set and tends
   to $z$.

Source: D. Rojas La Luz, P. Y. Yu and G. Craciun, *Generalized Lotka–Volterra systems and complex
balanced polyexponential systems*, SIAM Journal on Applied Mathematics 86 (2026) 371–388;
numbering of arXiv:2412.13367 (the version read): Theorem 4.6 for items 1 to 3 (its items 1 to 3
and the global attraction stated in its item 4) and Theorem 4.9 for item 4 (its items 1 and 2 and
the global stability stated in its item 3, where globally stable means attracting every solution
in the invariant set, Section 3.1). Derived here: the existence of the solutions; the stability in
items 2 and 4, from the Lyapunov functions of Theorem 4.6 item 4 and Theorem 4.9 item 3; and in
item 4 that a positive steady state of the unscaled system is one of the scaled system
(Theorem 4.9 states the other inclusion). -/
theorem globalStability [Finite V] {G : EGraph n V} {κ : V × V → ℝ} (hκ : ∀ e ∈ G.edges, 0 < κ e)
    {xstar : Fin n → ℝ} (hxstar : ∀ k, 0 < xstar k) (hcb : G.IsComplexBalanced κ xstar) :
    (∀ z : Fin n → ℝ, (∀ k, 0 < z k) →
      (G.glvField κ 1 z = 0 ↔ ∀ v ∈ G.network.stoichiometricSubspace,
        (fun k => Real.log (z k) - Real.log (xstar k)) ⬝ᵥ v = 0)) ∧
    (∀ z : Fin n → ℝ, (∀ k, 0 < z k) → G.glvField κ 1 z = 0 →
      G.IsComplexBalanced κ z ∧ ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin n → ℝ,
        (∀ t, 0 ≤ t → (∀ k, 0 < x t k) ∧ HasDerivAt x (G.glvField κ 1 (x t)) t) →
        dist (x 0) z < δ → ∀ t, 0 ≤ t → dist (x t) z < ε) ∧
    (∀ x₀ : Fin n → ℝ, (∀ k, 0 < x₀ k) →
      (∃! z : Fin n → ℝ, (∀ k, 0 < z k) ∧
        (fun k => Real.log (z k) - Real.log (x₀ k)) ∈ G.network.stoichiometricSubspace ∧
        G.glvField κ 1 z = 0) ∧
      (∃ x : ℝ → Fin n → ℝ, x 0 = x₀ ∧
        ∀ t, 0 ≤ t → (∀ k, 0 < x t k) ∧ HasDerivAt x (G.glvField κ 1 (x t)) t) ∧
      ∀ x : ℝ → Fin n → ℝ, x 0 = x₀ →
        (∀ t, 0 ≤ t → (∀ k, 0 < x t k) ∧ HasDerivAt x (G.glvField κ 1 (x t)) t) →
        ∀ z : Fin n → ℝ, (∀ k, 0 < z k) →
          (fun k => Real.log (z k) - Real.log (x₀ k)) ∈ G.network.stoichiometricSubspace →
          G.glvField κ 1 z = 0 → Tendsto x atTop (𝓝 z)) ∧
    ∀ d : Fin n → ℝ, (∀ k, 0 < d k) →
      (∀ z : Fin n → ℝ, (∀ k, 0 < z k) → (G.glvField κ d z = 0 ↔ G.glvField κ 1 z = 0)) ∧
      (∀ z : Fin n → ℝ, (∀ k, 0 < z k) → G.glvField κ d z = 0 →
        ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin n → ℝ,
          (∀ t, 0 ≤ t → (∀ k, 0 < x t k) ∧ HasDerivAt x (G.glvField κ d (x t)) t) →
          dist (x 0) z < δ → ∀ t, 0 ≤ t → dist (x t) z < ε) ∧
      ∀ x₀ : Fin n → ℝ, (∀ k, 0 < x₀ k) →
        (∃! z : Fin n → ℝ, (∀ k, 0 < z k) ∧
          (fun k => Real.log (z k) - Real.log (x₀ k)) ∈
            G.network.stoichiometricSubspace.map (LinearMap.mulLeft ℝ d) ∧
          G.glvField κ d z = 0) ∧
        (∃ x : ℝ → Fin n → ℝ, x 0 = x₀ ∧
          ∀ t, 0 ≤ t → (∀ k, 0 < x t k) ∧ HasDerivAt x (G.glvField κ d (x t)) t) ∧
        ∀ x : ℝ → Fin n → ℝ, x 0 = x₀ →
          (∀ t, 0 ≤ t → (∀ k, 0 < x t k) ∧ HasDerivAt x (G.glvField κ d (x t)) t) →
          (∀ t, 0 ≤ t → (fun k => Real.log (x t k) - Real.log (x₀ k)) ∈
            G.network.stoichiometricSubspace.map (LinearMap.mulLeft ℝ d)) ∧
          ∀ z : Fin n → ℝ, (∀ k, 0 < z k) →
            (fun k => Real.log (z k) - Real.log (x₀ k)) ∈
              G.network.stoichiometricSubspace.map (LinearMap.mulLeft ℝ d) →
            G.glvField κ d z = 0 → Tendsto x atTop (𝓝 z) := by
  have := Fintype.ofFinite V
  -- the steady states of the scaled system are those of `f`
  have hglv : ∀ d : Fin n → ℝ, (∀ k, 0 < d k) → ∀ z : Fin n → ℝ, (∀ k, 0 < z k) →
      (G.glvField κ d z = 0 ↔ G.field κ z = 0) := by
    intro d hd z hz
    constructor
    · intro h
      funext k
      have := congrFun h k
      simp only [glvField_apply, Pi.zero_apply] at this
      exact (mul_eq_zero.1 this).resolve_left (mul_pos (hd k) (hz k)).ne'
    · intro h
      funext k
      simp [glvField_apply, h]
  have hone : ∀ k, (0 : ℝ) < (1 : Fin n → ℝ) k := fun k => one_pos
  have hmap1 : G.network.stoichiometricSubspace.map (LinearMap.mulLeft ℝ (1 : Fin n → ℝ)) =
      G.network.stoichiometricSubspace := by
    rw [LinearMap.mulLeft_one, Submodule.map_id]
  -- the scaled statement
  have hscaled : ∀ d : Fin n → ℝ, (∀ k, 0 < d k) → ∀ x₀ : Fin n → ℝ, (∀ k, 0 < x₀ k) →
      (∃! z : Fin n → ℝ, (∀ k, 0 < z k) ∧
        (fun k => Real.log (z k) - Real.log (x₀ k)) ∈
          G.network.stoichiometricSubspace.map (LinearMap.mulLeft ℝ d) ∧
        G.glvField κ d z = 0) ∧
      (∃ x : ℝ → Fin n → ℝ, x 0 = x₀ ∧
        ∀ t, 0 ≤ t → (∀ k, 0 < x t k) ∧ HasDerivAt x (G.glvField κ d (x t)) t) ∧
      ∀ x : ℝ → Fin n → ℝ, x 0 = x₀ →
        (∀ t, 0 ≤ t → (∀ k, 0 < x t k) ∧ HasDerivAt x (G.glvField κ d (x t)) t) →
        (∀ t, 0 ≤ t → (fun k => Real.log (x t k) - Real.log (x₀ k)) ∈
          G.network.stoichiometricSubspace.map (LinearMap.mulLeft ℝ d)) ∧
        ∀ z : Fin n → ℝ, (∀ k, 0 < z k) →
          (fun k => Real.log (z k) - Real.log (x₀ k)) ∈
            G.network.stoichiometricSubspace.map (LinearMap.mulLeft ℝ d) →
          G.glvField κ d z = 0 → Tendsto x atTop (𝓝 z) := by
    intro d hd x₀ hx₀
    set ξ₀ : Fin n → ℝ := fun k => Real.log (x₀ k) with hξ₀
    set ξs : Fin n → ℝ := fun k => Real.log (xstar k) with hξs
    -- a positive state `z` in the set: `log z - ξ₀ ∈ D S`, and steady iff `log z - ξs ⊥ S`
    have hsteady : ∀ z : Fin n → ℝ, (∀ k, 0 < z k) → (G.glvField κ d z = 0 ↔
        ∀ v ∈ G.network.stoichiometricSubspace, ((fun k => Real.log (z k)) - ξs) ⬝ᵥ v = 0) := by
      intro z hz
      rw [hglv d hd z hz, field_eq_zero_iff hκ hxstar hcb hz]
      rfl
    refine ⟨?_, ?_, fun x hx0 hx => ?_⟩
    · obtain ⟨ζ, ⟨hζ₁, hζ₂⟩, huniq⟩ := existsUnique_scaled hd G.network.stoichiometricSubspace ξ₀ ξs
      refine ⟨fun k => Real.exp (ζ k), ⟨fun k => Real.exp_pos _, ?_, ?_⟩, ?_⟩
      · convert hζ₁ using 1
        funext k
        simp [hξ₀]
      · rw [hsteady _ fun k => Real.exp_pos _]
        simpa [Real.log_exp] using hζ₂
      · rintro z ⟨hz, hz₁, hz₂⟩
        rw [hsteady z hz] at hz₂
        have := huniq (fun k => Real.log (z k)) ⟨hz₁, hz₂⟩
        funext k
        rw [← Real.exp_log (hz k)]
        exact congrArg Real.exp (congrFun this k)
    · obtain ⟨ξ, hξ0, hξ⟩ := exists_solution hκ hxstar hcb hd ξ₀
      refine ⟨fun s k => Real.exp (ξ s k), ?_, exp_solution hξ⟩
      funext k
      simp only [hξ0, hξ₀, Real.exp_log (hx₀ k)]
    · have hξ := log_solution hx
      have hξ0 : (fun k => Real.log (x 0 k)) = ξ₀ := by rw [hx0]
      refine ⟨fun t ht => ?_, fun z hz hz₁ hz₂ => ?_⟩
      · have := sub_mem_of_solution hξ ht
        convert this using 1
        funext k
        simp [hx0]
      · have hz₁' : (fun k => Real.log (z k)) - (fun k => Real.log (x 0 k)) ∈
            G.network.stoichiometricSubspace.map (LinearMap.mulLeft ℝ d) := by
          convert hz₁ using 1
          funext k
          simp [hx0]
        have hlim := tendsto_of_solution hκ hxstar hcb hd hξ (ζ := fun k => Real.log (z k))
          hz₁' ((hsteady z hz).1 hz₂)
        have hexp : Tendsto (fun t k => Real.exp (Real.log (x t k))) atTop
            (𝓝 fun k => Real.exp (Real.log (z k))) :=
          tendsto_pi_nhds.2 fun k =>
            (Real.continuous_exp.tendsto _).comp
              ((continuous_apply k).continuousAt.tendsto.comp hlim)
        have e1 : (fun k => Real.exp (Real.log (z k))) = z := funext fun k => Real.exp_log (hz k)
        rw [e1] at hexp
        refine hexp.congr' ?_
        filter_upwards [eventually_ge_atTop 0] with t ht
        funext k
        exact Real.exp_log ((hx t ht).1 k)
  refine ⟨fun z hz => ?_, fun z hz hf => ?_, fun x₀ hx₀ => ?_, fun d hd => ⟨fun z hz => ?_,
    fun z hz hf => ?_, hscaled d hd⟩⟩
  · rw [hglv 1 hone z hz]
    exact field_eq_zero_iff hκ hxstar hcb hz
  · have hcbz := isComplexBalanced_of_field_eq_zero hκ hxstar hcb hz ((hglv 1 hone z hz).1 hf)
    exact ⟨hcbz, lyapunov_stable hκ hone hz hcbz⟩
  · have := hscaled 1 hone x₀ hx₀
    rw [hmap1] at this
    obtain ⟨h1, h2, h3⟩ := this
    exact ⟨h1, h2, fun x hx0 hx z hz hz₁ hz₂ => (h3 x hx0 hx).2 z hz hz₁ hz₂⟩
  · rw [hglv d hd z hz, hglv 1 hone z hz]
  · exact lyapunov_stable hκ hd hz
      (isComplexBalanced_of_field_eq_zero hκ hxstar hcb hz ((hglv d hd z hz).1 hf))

/-! ### Deficiency -/

namespace EGraph

section Deficiency

variable {G : EGraph n V}

variable (G) in
/-- The composition map `ℝ^V → ℝⁿ`, `eᵢ ↦ yᵢ`. -/
private noncomputable def compMap : (V → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun u := ∑ v, u v • G.vertex v
  map_add' u w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c u := by simp [mul_smul, Finset.smul_sum]

omit [DecidableEq V] in
private lemma compMap_apply (u : V → ℝ) : G.compMap u = ∑ v, u v • G.vertex v := rfl

private lemma compMap_single (i : V) : G.compMap (Pi.single i 1) = G.vertex i := by
  simp [compMap_apply, Pi.single_apply, ite_smul, Finset.sum_ite_eq']

omit [Fintype V] in
private lemma aux_vec_eq (r : G.edges) :
    (fun s => ((G.aux.prod r s : ℕ) : ℝ) - (G.aux.src r s : ℕ)) =
      (Pi.single r.1.2 (1 : ℝ) : V → ℝ) - Pi.single r.1.1 1 := by
  funext s
  simp only [aux, Pi.sub_apply, Pi.single_apply]
  split_ifs <;> simp

omit [Fintype V] in
private lemma aux_stoich_eq :
    G.aux.stoichiometricSubspace =
      Submodule.span ℝ (Set.range fun r : G.edges =>
        (Pi.single r.1.2 (1 : ℝ) : V → ℝ) - Pi.single r.1.1 1) := by
  rw [ReactionNetwork.stoichiometricSubspace]
  congr 1
  ext w
  simp only [Set.mem_range]
  exact exists_congr fun r => by rw [aux_vec_eq]

private lemma stoichiometricSubspace_eq_map :
    G.network.stoichiometricSubspace = G.aux.stoichiometricSubspace.map G.compMap := by
  rw [aux_stoich_eq, Submodule.map_span, network_stoichiometricSubspace]
  congr 1
  ext w
  constructor
  · rintro ⟨e, he, rfl⟩
    refine ⟨_, ⟨⟨e, he⟩, rfl⟩, ?_⟩
    simp only [map_sub, compMap_single]
  · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
    exact ⟨r.1, r.2, by simp only [map_sub, compMap_single]⟩

omit [Fintype V] [DecidableEq V] in
private lemma finrank_map_add_finrank_ker_inf {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [FiniteDimensional ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂] (f : W₁ →ₗ[ℝ] W₂)
    (P : Submodule ℝ W₁) :
    Module.finrank ℝ (P.map f) + Module.finrank ℝ ↥(LinearMap.ker f ⊓ P) =
      Module.finrank ℝ P := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict P)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have he : (LinearMap.ker f).comap P.subtype = (LinearMap.ker f ⊓ P).comap P.subtype := by
    rw [Submodule.comap_inf, Submodule.comap_subtype_self, inf_top_eq]
  rw [he, (Submodule.comapSubtypeEquivOfLe inf_le_right).finrank_eq] at h
  exact h

-- `dim Δ = |V| - ℓ` for the span `Δ` of the edge vectors `eⱼ - eᵢ` (main's rank identity).
private lemma finrank_aux_stoich :
    (Module.finrank ℝ G.aux.stoichiometricSubspace : ℤ) = Fintype.card V -
      Nat.card (SimpleGraph.fromRel fun u v : V => (u, v) ∈ G.edges).ConnectedComponent := by
  have h := MathlibExt.Biology.Dynamics.DeficiencyZero.finrank_span_incidence_eq
    (ρ := G.edges) (fun r => r.1.1) (fun r => r.1.2)
    (SimpleGraph.fromRel fun u v : V => (u, v) ∈ G.edges) (by
      intro c c'
      simp only [SimpleGraph.fromRel_adj]
      refine and_congr_right fun _ => ⟨?_, ?_⟩
      · rintro (h | h)
        · exact ⟨⟨(c, c'), h⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨(c', c), h⟩, Or.inr ⟨rfl, rfl⟩⟩
      · rintro ⟨r, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl r.2
        · exact Or.inr r.2)
  rw [aux_stoich_eq, h]
  have hle : Nat.card (SimpleGraph.fromRel fun u v : V => (u, v) ∈ G.edges).ConnectedComponent ≤
      Fintype.card V := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_surjective _
      fun c => SimpleGraph.ConnectedComponent.ind (fun v => ⟨v, rfl⟩) c
  push_cast [Nat.cast_sub hle]
  ring

-- The deficiency is `dim (ker Y ∩ Δ)` for the composition map `Y : eᵢ ↦ yᵢ`.
private lemma deficiency_eq :
    G.deficiency = Module.finrank ℝ ↥(LinearMap.ker G.compMap ⊓ G.aux.stoichiometricSubspace) := by
  have h1 := finrank_map_add_finrank_ker_inf G.compMap G.aux.stoichiometricSubspace
  rw [← stoichiometricSubspace_eq_map] at h1
  have h2 := finrank_aux_stoich (G := G)
  rw [deficiency]
  have := congrArg (Nat.cast : ℕ → ℤ) h1
  push_cast at this
  linarith

private lemma deficiency_eq_zero_iff :
    G.deficiency = 0 ↔ LinearMap.ker G.compMap ⊓ G.aux.stoichiometricSubspace = ⊥ := by
  rw [deficiency_eq, Nat.cast_eq_zero, Submodule.finrank_eq_zero]

omit [Fintype V] in
-- The auxiliary network has deficiency zero: its complexes are unit vectors.
private lemma aux_deficiency [Finite V] : G.aux.deficiency = 0 := by
  have := Fintype.ofFinite V
  have hsingle : ∀ c ∈ Set.range G.aux.src ∪ Set.range G.aux.prod,
      ∃ w, c = (Pi.single w 1 : V → ℕ) := by
    rintro c (⟨r, rfl⟩ | ⟨r, rfl⟩)
    · exact ⟨r.1.1, rfl⟩
    · exact ⟨r.1.2, rfl⟩
  refine G.aux.complexes_linkage_finrank_eq_zero_of_linearIndependent _ rfl _ rfl ?_
  rw [linearIndependent_iff']
  intro t g hg c hc
  obtain ⟨w, hw⟩ := hsingle c.1 c.2
  have := congrFun hg w
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  rw [Finset.sum_eq_single c] at this
  · rw [hw] at this
    simpa using this
  · intro c' _ hc'
    obtain ⟨w', hw'⟩ := hsingle c'.1 c'.2
    have hww : w' ≠ w := by
      rintro rfl
      exact hc' (Subtype.ext (hw'.trans hw.symm))
    rw [hw']
    simp [hww.symm]
  · intro h
    exact absurd hc h

omit [Fintype V] in
private lemma aux_isWR_iff : G.aux.IsWeaklyReversible ↔ G.IsWR := by
  constructor
  · intro h e he
    have hpath := h ⟨e, he⟩
    -- every complex on a path of the auxiliary network is a unit vector
    have key : ∀ c c' : V → ℕ, Relation.ReflTransGen G.aux.Reacts c c' →
        ∀ u v, c = Pi.single u 1 → c' = Pi.single v 1 →
          Relation.ReflTransGen (fun a b => (a, b) ∈ G.edges) u v := by
      intro c c' hcc'
      induction hcc' using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro u v hu hv
        rw [(single_eq_single_iff u v).1 (hu.symm.trans hv)]
      | head hstep _ ih =>
        rename_i a b
        intro u v hu hv
        obtain ⟨r, hra, hrb⟩ := hstep
        have hu' : r.1.1 = u := (single_eq_single_iff _ _).1 (hra.trans hu)
        exact Relation.ReflTransGen.head (hu' ▸ r.2) (ih r.1.2 v hrb.symm hv)
    exact key _ _ hpath e.2 e.1 rfl rfl
  · intro h r
    exact (h r.1 r.2).lift (fun u => (Pi.single u 1 : V → ℕ))
      (fun a b hab => ⟨⟨(a, b), hab⟩, rfl, rfl⟩)

omit [Fintype V] in
private lemma aux_isWeaklyReversible_iff :
    G.aux.IsWeaklyReversible ↔ G.network.IsWeaklyReversible :=
  G.aux_isWR_iff.trans G.network_isWeaklyReversible_iff.symm

variable {κ : V × V → ℝ}

-- With a positive complex-balanced state `cs` of the auxiliary network, complex balance of `G`
-- at `x` is a linear system for `log x`.
private lemma isComplexBalanced_iff_of_aux (hκ : ∀ e ∈ G.edges, 0 < κ e) {cs : V → ℝ}
    (hcs : ∀ v, 0 < cs v) (hcbs : G.aux.IsComplexBalanced (fun r => κ r.1) cs)
    {x : Fin n → ℝ} (hx : ∀ k, 0 < x k) :
    G.IsComplexBalanced κ x ↔ ∀ e ∈ G.edges,
      (fun k => Real.log (x k)) ⬝ᵥ (G.vertex e.2 - G.vertex e.1) =
        Real.log (cs e.2) - Real.log (cs e.1) := by
  have hk : ∀ r : G.edges, 0 < κ r.1 := fun r => hκ r.1 r.2
  rw [← isComplexBalanced_aux_iff]
  have hset := Set.ext_iff.1 (G.aux.positiveEquilibria_eq hk hcs hcbs) (G.mono x)
  simp only [Set.mem_ofPred_eq] at hset
  have h1 : G.aux.IsComplexBalanced (fun r => κ r.1) (G.mono x) ↔
      G.aux.massActionField (fun r => κ r.1) (G.mono x) = 0 :=
    ⟨G.aux.massActionField_eq_zero_of_isComplexBalanced,
      G.aux.isComplexBalanced_of_massActionField_eq_zero hk hcs hcbs (G.mono_pos hx)⟩
  rw [h1]
  have h2 : G.aux.massActionField (fun r => κ r.1) (G.mono x) = 0 ↔
      ∀ v ∈ G.aux.stoichiometricSubspace,
        (fun s => Real.log (G.mono x s) - Real.log (cs s)) ⬝ᵥ v = 0 :=
    ⟨fun h => (hset.1 ⟨G.mono_pos hx, h⟩).2, fun h => (hset.2 ⟨G.mono_pos hx, h⟩).2⟩
  rw [h2, aux_orth_iff]
  refine forall₂_congr fun e _ => ?_
  simp only [log_mono G hx]
  have hdot : (fun k => Real.log (x k)) ⬝ᵥ (G.vertex e.2 - G.vertex e.1) =
      (∑ k, G.vertex e.2 k * Real.log (x k)) - ∑ k, G.vertex e.1 k * Real.log (x k) := by
    simp only [dotProduct, Pi.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hdot]
  constructor <;> intro h <;> linarith

-- The linear map `ξ ↦ (ξ · (yⱼ - yᵢ))_{(i,j) ∈ E}`.
private noncomputable def edgeMap (G : EGraph n V) : (Fin n → ℝ) →ₗ[ℝ] (G.edges → ℝ) where
  toFun ξ r := ξ ⬝ᵥ (G.vertex r.1.2 - G.vertex r.1.1)
  map_add' ξ ζ := by
    funext r
    simp only [add_dotProduct, dotProduct_sub, Pi.add_apply]
    ring
  map_smul' c ξ := by
    funext r
    simp only [smul_dotProduct, dotProduct_sub, smul_eq_mul, Pi.smul_apply, RingHom.id_apply]
    ring

-- Deficiency zero makes the system `ξ · (yⱼ - yᵢ) = ηⱼ - ηᵢ` solvable for every `η`.
private lemma exists_solution_of_ker
    (hker : LinearMap.ker G.compMap ⊓ G.aux.stoichiometricSubspace = ⊥) (η : V → ℝ) :
    ∃ ξ : Fin n → ℝ, ∀ e ∈ G.edges, ξ ⬝ᵥ (G.vertex e.2 - G.vertex e.1) = η e.2 - η e.1 := by
  have hb : (fun r : G.edges => η r.1.2 - η r.1.1) ∈ LinearMap.range (edgeMap G) := by
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro f hf
    rw [Submodule.mem_dualAnnihilator] at hf
    set α : G.edges → ℝ := fun r => f (Pi.single r 1) with hα
    have hfapp : ∀ v : G.edges → ℝ, f v = ∑ r, α r * v r := by
      intro v
      conv_lhs => rw [← Finset.univ_sum_single v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show (Pi.single r (v r) : G.edges → ℝ) = v r • Pi.single r 1 by
        funext s
        by_cases h : s = r <;> simp [h], map_smul, smul_eq_mul, mul_comm]
    -- `∑ α_r (yⱼ - yᵢ) = 0`
    set w : Fin n → ℝ := ∑ r : G.edges, α r • (G.vertex r.1.2 - G.vertex r.1.1) with hw
    have hw0 : w = 0 := by
      have h := hf (edgeMap G w) ⟨w, rfl⟩
      rw [hfapp] at h
      have : w ⬝ᵥ w = ∑ r, α r * edgeMap G w r := by
        simp only [hw, edgeMap, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_sum, dotProduct_smul,
          smul_eq_mul]
      rw [← this] at h
      exact dotProduct_self_eq_zero.1 h
    set u : V → ℝ := ∑ r : G.edges, α r • ((Pi.single r.1.2 (1 : ℝ) : V → ℝ) - Pi.single r.1.1 1)
      with hu
    have hu0 : u = 0 := by
      have hmem : u ∈ LinearMap.ker G.compMap ⊓ G.aux.stoichiometricSubspace := by
        refine Submodule.mem_inf.2 ⟨LinearMap.mem_ker.2 ?_, ?_⟩
        · rw [hu, map_sum]
          simp only [map_smul, map_sub, compMap_single]
          exact hw0
        · rw [aux_stoich_eq]
          exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _
            (Submodule.subset_span ⟨r, rfl⟩)
      rw [hker, Submodule.mem_bot] at hmem
      exact hmem
    rw [hfapp]
    have : ∑ r : G.edges, α r * (η r.1.2 - η r.1.1) = η ⬝ᵥ u := by
      simp only [hu, dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_sub]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [dotProduct, Pi.single_apply]
    rw [this, hu0, dotProduct_zero]
  obtain ⟨ξ, hξ⟩ := hb
  exact ⟨ξ, fun e he => congrFun hξ ⟨e, he⟩⟩

end Deficiency

end EGraph

namespace EGraph

section DeficiencyZero

variable {G : EGraph n V} {κ : V × V → ℝ}

-- With deficiency zero, `f(x) = 0` makes the auxiliary field vanish at `x^{yᵢ}`.
private lemma aux_field_eq_zero_of_field (hδ : G.deficiency = 0) (κ : V × V → ℝ)
    (x : Fin n → ℝ) (hf : G.field κ x = 0) :
    G.aux.massActionField (fun r => κ r.1) (G.mono x) = 0 := by
  have hmem : G.aux.massActionField (fun r => κ r.1) (G.mono x) ∈
      LinearMap.ker G.compMap ⊓ G.aux.stoichiometricSubspace := by
    refine Submodule.mem_inf.2 ⟨LinearMap.mem_ker.2 ?_, G.aux.massActionField_mem _ _⟩
    rw [compMap_apply, sum_aux_smul_vertex, hf]
  rw [deficiency_eq_zero_iff.1 hδ, Submodule.mem_bot] at hmem
  exact hmem

omit [DecidableEq V] in
-- Deficiency zero without weak reversibility: `f` has no positive zero, for any positive weights.
private lemma field_ne_zero (hδ : G.deficiency = 0) (hwr : ¬ G.network.IsWeaklyReversible)
    (hκ : ∀ e ∈ G.edges, 0 < κ e) {x : Fin n → ℝ} (hx : ∀ k, 0 < x k) : G.field κ x ≠ 0 := by
  classical
  intro hf
  have hk : ∀ r : G.edges, 0 < κ r.1 := fun r => hκ r.1 r.2
  exact G.aux.not_exists_positive_equilibrium aux_deficiency
    (fun h => hwr (aux_isWeaklyReversible_iff.1 h)) hk
    ⟨G.mono x, G.mono_pos hx, aux_field_eq_zero_of_field hδ κ x hf⟩

omit [DecidableEq V] in
-- Deficiency zero without weak reversibility: no positive periodic solution. Integrating
-- `d(log x)/dt = f(x)` over a period gives positive weights `αᵢⱼ` with `∑ αᵢⱼ (yⱼ - yᵢ) = 0`.
private lemma not_periodic (hδ : G.deficiency = 0) (hwr : ¬ G.network.IsWeaklyReversible)
    (hκ : ∀ e ∈ G.edges, 0 < κ e) {x : ℝ → Fin n → ℝ} {T : ℝ} (hT : 0 < T)
    (hx : ∀ t, 0 ≤ t → (∀ k, 0 < x t k) ∧ HasDerivAt x (G.glvField κ 1 (x t)) t)
    (hper : ∀ t, 0 ≤ t → x (t + T) = x t) : False := by
  classical
  have hcx : ∀ t, 0 ≤ t → ContinuousAt x t := fun t ht => (hx t ht).2.continuousAt
  have hcont : ∀ e : V × V,
      ContinuousOn (fun t => κ e * ∏ j, x t j ^ G.vertex e.1 j) (Set.uIcc 0 T) := by
    intro e
    refine continuousOn_const.mul (continuousOn_finsetProd _ fun j _ => ?_)
    intro t ht
    rw [Set.uIcc_of_le hT.le] at ht
    exact (((continuous_apply j).continuousAt.comp (hcx t ht.1)).rpow_const
      (Or.inl ((hx t ht.1).1 j).ne')).continuousWithinAt
  set α : V × V → ℝ := fun e => ∫ t in (0 : ℝ)..T, κ e * ∏ j, x t j ^ G.vertex e.1 j with hα
  have hαpos : ∀ e ∈ G.edges, 0 < α e := by
    intro e he
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hcont e).intervalIntegrable
      (fun t ht => mul_pos (hκ e he) (Finset.prod_pos fun j _ =>
        Real.rpow_pos_of_pos ((hx t ht.1.le).1 j) _)) hT
  -- `∫₀ᵀ f(x(t))ₖ dt = log xₖ(T) - log xₖ(0) = 0`
  have hξ := log_solution hx
  have hint : ∀ k, ∫ t in (0 : ℝ)..T, G.field κ (x t) k = 0 := by
    intro k
    have hderiv : ∀ t ∈ Set.uIcc 0 T,
        HasDerivAt (fun s => Real.log (x s k)) (G.field κ (x t) k) t := by
      intro t ht
      rw [Set.uIcc_of_le hT.le] at ht
      have := hasDerivAt_pi.1 (hξ t ht.1) k
      have hexp : (fun j => Real.exp (Real.log (x t j))) = x t :=
        funext fun j => Real.exp_log ((hx t ht.1).1 j)
      simp only [xiField, Pi.one_apply, one_mul, hexp] at this
      exact this
    have hfc : ContinuousOn (fun t => G.field κ (x t) k) (Set.uIcc 0 T) := by
      have e : (fun t => G.field κ (x t) k) = fun t => ∑ e ∈ G.edges,
          κ e * (∏ j, x t j ^ G.vertex e.1 j) * (G.vertex e.2 k - G.vertex e.1 k) := by
        funext t
        simp [field_eq_sum, Finset.sum_apply, mul_assoc]
      rw [e]
      exact continuousOn_finsetSum _ fun e _ => (hcont e).mul continuousOn_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hfc.intervalIntegrable,
      show T = 0 + T by ring, hper 0 le_rfl, sub_self]
  -- the field of the weights `α` at the point with all coordinates `1` vanishes
  have hfield1 : G.field α (fun _ => 1) = 0 := by
    funext k
    have h := hint k
    have e : (fun t => G.field κ (x t) k) = fun t => ∑ e ∈ G.edges,
        κ e * (∏ j, x t j ^ G.vertex e.1 j) * (G.vertex e.2 k - G.vertex e.1 k) := by
      funext t
      simp [field_eq_sum, Finset.sum_apply, mul_assoc]
    rw [e, intervalIntegral.integral_finsetSum] at h
    · simp only [intervalIntegral.integral_mul_const] at h
      simp only [field_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
        Real.one_rpow,
        Finset.prod_const_one, mul_one, Pi.zero_apply, hα]
      exact h
    · intro e _
      exact ((hcont e).mul continuousOn_const).intervalIntegrable
  exact field_ne_zero hδ hwr hαpos (fun _ => one_pos) hfield1

-- Deficiency `δ > 0` for a weakly reversible E-graph: weights with no complex-balanced state.
private lemma exists_weights_not_complexBalanced (hwr : G.network.IsWeaklyReversible)
    (hker : LinearMap.ker G.compMap ⊓ G.aux.stoichiometricSubspace ≠ ⊥) :
    ∃ κ : V × V → ℝ, (∀ e ∈ G.edges, 0 < κ e) ∧
      ¬ ∃ x : Fin n → ℝ, (∀ k, 0 < x k) ∧ G.IsComplexBalanced κ x := by
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  obtain ⟨huY, huΔ⟩ := Submodule.mem_inf.1 hu
  rw [aux_stoich_eq, Submodule.mem_span_range_iff_exists_fun] at huΔ
  obtain ⟨α, hα⟩ := huΔ
  -- a positive balanced vector `ψ` for unit weights, from the deficiency-zero theorem
  have hk1 : ∀ r : G.edges, (0 : ℝ) < (fun _ : V × V => (1 : ℝ)) r.1 := fun _ => one_pos
  obtain ⟨ψ, ⟨hψ, -, hψ0⟩, -⟩ := G.aux.existsUnique_equilibrium aux_deficiency
    (aux_isWeaklyReversible_iff.2 hwr) hk1 (x₀ := fun _ => 1) fun _ => one_pos
  have hcbψ := (aux_isComplexBalanced_iff (fun _ => 1) ψ).2 hψ0
  set b : V → ℝ := fun v => Real.exp (u v) with hb
  set κ : V × V → ℝ := fun e => ψ e.1 / b e.1 with hκdef
  have hκ : ∀ e ∈ G.edges, 0 < κ e := fun e _ => div_pos (hψ _) (Real.exp_pos _)
  -- `b` is complex balanced for `κ`: the fluxes `κᵢⱼ bᵢ = ψᵢ` balance
  have hcbb : G.aux.IsComplexBalanced (fun r => κ r.1) b := by
    intro z
    have := hcbψ z
    simp only [ReactionNetwork.rate, aux, prod_pow_single] at this ⊢
    have e1 : ∀ r : G.edges, κ r.1 * b r.1.1 = 1 * ψ r.1.1 := fun r => by
      simp only [hκdef, hb]
      field_simp [(Real.exp_pos (u r.1.1)).ne']
    simp only [e1]
    exact this
  refine ⟨κ, hκ, ?_⟩
  rintro ⟨x, hx, hcbx⟩
  have hsys := (isComplexBalanced_iff_of_aux hκ (fun v => Real.exp_pos _) hcbb hx).1 hcbx
  simp only [Real.log_exp] at hsys
  have hYu : G.compMap u = ∑ r : G.edges, α r • (G.vertex r.1.2 - G.vertex r.1.1) := by
    rw [← hα, map_sum]
    simp only [map_smul, map_sub, compMap_single]
  have h1 : ∑ r : G.edges, α r * (u r.1.2 - u r.1.1) =
      (fun k => Real.log (x k)) ⬝ᵥ G.compMap u := by
    rw [hYu, dotProduct_sum]
    simp only [dotProduct_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun r _ => by rw [hsys r.1 r.2]
  have h2 : u ⬝ᵥ (∑ r : G.edges, α r • ((Pi.single r.1.2 (1 : ℝ) : V → ℝ) - Pi.single r.1.1 1)) =
      ∑ r : G.edges, α r * (u r.1.2 - u r.1.1) := by
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_sub]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [dotProduct, Pi.single_apply]
  rw [hα, h1, LinearMap.mem_ker.1 huY, dotProduct_zero] at h2
  exact hu0 (dotProduct_self_eq_zero.1 h2)

end DeficiencyZero

end EGraph

open EGraph in
/-- **Complex balance for every choice of weights.** An E-graph `G` has, for every choice of
positive edge weights $\kappa$, a positive complex-balanced state of the generalized Lotka–Volterra
system generated by $(G, \kappa)$ exactly when `G` is weakly reversible (`G.network` is: for every
edge $(i, j)$ there is a directed path of reactions of `G.network` from $y_j$ back to $y_i$, with
$y_i$ the vertex positions) and has deficiency zero.

Source: D. Rojas La Luz, P. Y. Yu and G. Craciun, *Generalized Lotka–Volterra systems and complex
balanced polyexponential systems*, SIAM Journal on Applied Mathematics 86 (2026) 371–388;
numbering of arXiv:2412.13367 (the version read), Theorem 4.7. -/
theorem forall_exists_isComplexBalanced_iff {G : EGraph n V} :
    (∀ κ : V × V → ℝ, (∀ e ∈ G.edges, 0 < κ e) →
      ∃ x : Fin n → ℝ, (∀ k, 0 < x k) ∧ G.IsComplexBalanced κ x) ↔
      G.network.IsWeaklyReversible ∧ G.deficiency = 0 := by
  constructor
  · intro h
    have hwr : G.network.IsWeaklyReversible := by
      by_contra hwr
      obtain ⟨x, hx, hcbx⟩ := h (fun _ => 1) (fun _ _ => one_pos)
      have hk : ∀ r : G.edges, (0 : ℝ) < (fun _ : V × V => (1 : ℝ)) r.1 := fun _ => one_pos
      exact G.aux.not_exists_positive_equilibrium aux_deficiency
        (fun h' => hwr (aux_isWeaklyReversible_iff.1 h')) hk
        ⟨G.mono x, G.mono_pos hx, G.aux.massActionField_eq_zero_of_isComplexBalanced
          ((isComplexBalanced_aux_iff _ x).2 hcbx)⟩
    refine ⟨hwr, ?_⟩
    by_contra hδ
    obtain ⟨κ, hκ, hno⟩ := exists_weights_not_complexBalanced hwr
      fun h' => hδ (deficiency_eq_zero_iff.2 h')
    exact hno (h κ hκ)
  · rintro ⟨hwr, hδ⟩ κ hκ
    have hk : ∀ r : G.edges, 0 < κ r.1 := fun r => hκ r.1 r.2
    -- a positive steady state of the auxiliary network, from the deficiency-zero theorem
    obtain ⟨cs, ⟨hcs, -, hcs0⟩, -⟩ := G.aux.existsUnique_equilibrium aux_deficiency
      (aux_isWeaklyReversible_iff.2 hwr) hk (x₀ := fun _ => 1) fun _ => one_pos
    have hcbs := (aux_isComplexBalanced_iff κ cs).2 hcs0
    obtain ⟨ξ, hξ⟩ := exists_solution_of_ker (deficiency_eq_zero_iff.1 hδ)
      (fun v => Real.log (cs v))
    refine ⟨fun k => Real.exp (ξ k), fun k => Real.exp_pos _, ?_⟩
    rw [isComplexBalanced_iff_of_aux hκ hcs hcbs fun k => Real.exp_pos _]
    intro e he
    simpa [Real.log_exp] using hξ e he

open EGraph in
/-- **Deficiency zero.** Let `G` be an E-graph of deficiency zero, with vertex positions $y_i$,
let $S$ be the stoichiometric subspace of `G.network` (the span of the edge vectors $y_j - y_i$),
let $\kappa$ be positive edge weights, and consider the generalized Lotka–Volterra system
$dx/dt = \operatorname{diag}(x) f_{(G,\kappa)}(x)$, with $f_{(G,\kappa)}$ the mass-action field
of `G.network`. Call `G` weakly reversible when `G.network` is: for every edge $(i, j)$ there is
a directed path of reactions of `G.network` from $y_j$ back to $y_i$.

1. If `G` is weakly reversible, then for every positive $x_0$ the compatibility manifold of $x_0$
   (the positive $x$ with $\log x - \log x_0 \in S$) contains exactly one positive steady state
   $z$; every positive steady state is complex balanced and stable (for every $\varepsilon > 0$
   there is $\delta > 0$ such that every positive solution on $[0, \infty)$ that starts within
   $\delta$ of it stays within $\varepsilon$ of it); there is a positive solution on
   $[0, \infty)$ from $x_0$, and every positive solution on $[0, \infty)$ from $x_0$ tends to $z$.
2. If `G` is not weakly reversible, the system has no positive steady state and no positive
   solution on $[0, \infty)$ that is periodic with a positive period.

Source: D. Rojas La Luz, P. Y. Yu and G. Craciun, *Generalized Lotka–Volterra systems and complex
balanced polyexponential systems*, SIAM Journal on Applied Mathematics 86 (2026) 371–388;
numbering of arXiv:2412.13367 (the version read), Theorem 4.8, with its last sentence (a positive
steady state is complex balanced and globally stable within its compatibility manifold), where
globally stable means attracting every solution in the manifold (Section 3.1). Derived here, in
item 1: the stability, from the Lyapunov function of Theorem 4.6 item 4, and the existence of the
solutions. -/
theorem deficiencyZero {G : EGraph n V} (hδ : G.deficiency = 0) {κ : V × V → ℝ}
    (hκ : ∀ e ∈ G.edges, 0 < κ e) :
    (G.network.IsWeaklyReversible → ∀ x₀ : Fin n → ℝ, (∀ k, 0 < x₀ k) →
      (∃! z : Fin n → ℝ, (∀ k, 0 < z k) ∧
        (fun k => Real.log (z k) - Real.log (x₀ k)) ∈ G.network.stoichiometricSubspace ∧
        G.glvField κ 1 z = 0) ∧
      (∀ z : Fin n → ℝ, (∀ k, 0 < z k) → G.glvField κ 1 z = 0 →
        G.IsComplexBalanced κ z ∧ ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin n → ℝ,
          (∀ t, 0 ≤ t → (∀ k, 0 < x t k) ∧ HasDerivAt x (G.glvField κ 1 (x t)) t) →
          dist (x 0) z < δ → ∀ t, 0 ≤ t → dist (x t) z < ε) ∧
      (∃ x : ℝ → Fin n → ℝ, x 0 = x₀ ∧
        ∀ t, 0 ≤ t → (∀ k, 0 < x t k) ∧ HasDerivAt x (G.glvField κ 1 (x t)) t) ∧
      ∀ x : ℝ → Fin n → ℝ, x 0 = x₀ →
        (∀ t, 0 ≤ t → (∀ k, 0 < x t k) ∧ HasDerivAt x (G.glvField κ 1 (x t)) t) →
        ∀ z : Fin n → ℝ, (∀ k, 0 < z k) →
          (fun k => Real.log (z k) - Real.log (x₀ k)) ∈ G.network.stoichiometricSubspace →
          G.glvField κ 1 z = 0 → Tendsto x atTop (𝓝 z)) ∧
    (¬ G.network.IsWeaklyReversible →
      (∀ z : Fin n → ℝ, (∀ k, 0 < z k) → G.glvField κ 1 z ≠ 0) ∧
      ∀ (x : ℝ → Fin n → ℝ) (T : ℝ), 0 < T →
        (∀ t, 0 ≤ t → (∀ k, 0 < x t k) ∧ HasDerivAt x (G.glvField κ 1 (x t)) t) →
        ¬ ∀ t, 0 ≤ t → x (t + T) = x t) := by
  refine ⟨fun hwr x₀ hx₀ => ?_, fun hwr => ⟨fun z hz hz0 => ?_, fun x T hT hx hper =>
    not_periodic hδ hwr hκ hT hx hper⟩⟩
  · obtain ⟨xs, hxs, hcbs⟩ := forall_exists_isComplexBalanced_iff.2 ⟨hwr, hδ⟩ κ hκ
    obtain ⟨-, h2, h3, -⟩ := globalStability hκ hxs hcbs
    obtain ⟨h31, h32, h33⟩ := h3 x₀ hx₀
    exact ⟨h31, h2, h32, h33⟩
  · have hf : G.field κ z = 0 := by
      funext k
      have := congrFun hz0 k
      simp only [glvField_apply, Pi.one_apply, one_mul, Pi.zero_apply] at this
      exact (mul_eq_zero.1 this).resolve_left (hz k).ne'
    exact field_ne_zero hδ hwr hκ hz hf

end Domains.Biology.Dynamics.ComplexBalancedGLV
