/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EndpointMapMultigraph.OrientedIncidence
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MathlibExt.LinearAlgebra.Matrix.ObtuseFamily
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Positive coupling weights realizing a phase-locked Kuramoto pattern

A Kuramoto network `θ̇_i = ω_i + ∑_j A_ij sin(θ_j - θ_i)` on a multigraph with weights `δ` on its
oriented edges (`kuramotoNetworkField`, `edgeCouplingMatrix`) has the matrix form
`θ̇ = ω - B D(x) δ`, where `B` is the oriented incidence matrix
(`EndpointMapMultigraph.orientedIncidence`), `x_e = θ_{head e} - θ_{tail e}` and
`D(x) = diag(sin x_e)` (`phaseSineMatrix`). On a phase-locked trajectory every oscillator rotates
at the mean natural frequency, and the phase differences `x` satisfy `B D(x) δ = ω̃`, the centered
natural frequencies (`centeredFrequencies`). This file studies when that linear equation has
nonnegative or positive solutions `δ`.

## Main results

* `kuramotoNetworkField_edgeCouplingMatrix`: the matrix form `θ̇ = ω - B D(x) δ`, and
  `edgeCouplingMatrix_transpose`: the coupling matrix of edge weights is symmetric.
* `kuramoto_phaseLocked`: a solution with constant phase differences rotates at the mean
  frequency, satisfies `B D(x) δ = ω̃`, and has time-averaged cosines `cos x_ij`; conversely, every
  solution `x` of `B D(x) δ = ω̃` gives a phase-locked solution.
* `exists_nonneg_weights_iff_mem_hull`: `δ ≥ 0` exists exactly when the target lies in the cone of
  the columns of `B̄ = B sign(D(x))` (`signedIncidenceMatrix`), and
  `exists_nonneg_weights_iff_of_sign_eq`: feasibility depends on `x` only through the signs of
  `sin x_e`.
* `exists_nonneg_weights_of_obtuse`: on a set `S` of edges with pairwise obtuse columns of
  `B D(x)`, positive projections of the target and the target in the range of `B_{:,S}`, the
  weights `δ_S = X ω̃` on `S` and `0` elsewhere work, where `X = (Cᵀ C)⁻¹ Cᵀ` satisfies the four
  Penrose equations for `C = B_{:,S} D_{S,S}(x)`, and `δ_S` is positive.
* `exists_pos_weights_of_hamiltonianPath`: a directed Hamiltonian path of the graph of `B̄`
  (`IsIncidenceHamiltonianPath`) with positive projections gives weights `δ > 0`, and
  `hamiltonianPath_condition_iff`: these projections are positive exactly when the natural
  frequencies increase along the path.
* `existsUnique_isOptimalWeightCorrection`: the minimal correction of given weights has a closed
  convex feasible set and a strictly convex objective, is feasible exactly when the target lies in
  the cone of the columns of `B̄`, and then has a unique minimizer (`IsOptimalWeightCorrection`).

## Implementation notes

* **The graph.** Graphs are multigraphs given by endpoint maps `head tail : E → V`, as in
  `MathlibExt.Combinatorics.EndpointMapMultigraph`, with `B = orientedIncidence head tail`, which
  is `+1` at `head e` and `-1` at `tail e`. The source takes an undirected graph with edges
  `(i, j)`, `i < j`, oriented from `i` to `j`; that is the case `tail (i, j) = i`,
  `head (i, j) = j`. No result needs the graph to be connected; a Hamiltonian path makes it
  connected.
* **Generality.** The cone criterion, the sign invariance, the obtuse-set condition and the optimal
  correction hold for every real matrix `B` and every target `w`; the source states them for the
  oriented incidence matrix and the centered natural frequencies. The phase differences `x` need not
  come from phases.
* **The pseudoinverse.** Mathlib does not define the Moore–Penrose pseudoinverse `C†` of a
  rectangular matrix, which the source's formula `δ_S = C† ω̃` uses for
  `C = B_{:,S} D_{S,S}(x)`. In the obtuse-set condition `Cᵀ C` is invertible, and
  `exists_nonneg_weights_of_obtuse` states the four Penrose equations for `X = (Cᵀ C)⁻¹ Cᵀ`,
  which determine `C†`, so `X = C†`. The columns of `C` are linearly independent by conditions (a)
  and (b) alone (`linearIndependent_of_dotProduct_nonpos`), so the source's passage to an
  independent subset of `S` when they are not is never needed, and `δ_S` is strictly positive
  (`pos_of_sum_smul_eq_of_dotProduct_nonpos`), where the source states `δ_S ≥ 0`.
* **Hamiltonian paths.** A path is given by an ordering `order : Fin (k + 1) ≃ V` of the vertices
  and arcs `arcs : Fin k → E` whose columns in `B̄` are `e_{order (i+1)} - e_{order i}`. The proof
  writes the target minus a small positive weight `ε` on every edge off the path as a combination
  of the path columns, using `mem_range_orientedIncidence_iff` for the path, and solves on the path
  with the obtuse-set argument.
* **Time averages.** The correlation `ρ_ij = ⟨cos(θ_j(t) - θ_i(t))⟩_t` of the source is read as the
  limit as `T → ∞` of `(1/T) ∫_0^T cos(θ_j(t) - θ_i(t)) dt`.
* **The optimal correction.** The source minimizes `‖α‖₂`; `IsOptimalWeightCorrection` minimizes
  `∑_e α_e² = ‖α‖₂²`, which has the same minimizers. The source remarks after Problem (11) that it
  may admit multiple minimizers; for this objective the minimizer is unique, since the objective
  is strictly convex and the feasible set convex (`existsUnique_isOptimalWeightCorrection`).

## References

* T. Menara, G. Baggio, D. S. Bassett and F. Pasqualetti, "Functional control of oscillator
  networks", Nature Communications 13 (2022), 4721: Eqs. (1)–(6) and (11); Results, "Feasible
  functional patterns in positive networks" and "Optimal interventions for desired functional
  patterns"; Methods, "Matrix form of Eq. (1) and phase-locked solutions" and "Existence of a
  strictly positive solution to Problem 5".
-/

@[expose] public section

open Finset Matrix Filter
open scoped Topology

namespace Domains.Biology.Neuroscience.KuramotoPositiveCoupling

open EndpointMapMultigraph

variable {V E : Type*}

/-! ### Definitions -/

/-- **Vector field of a Kuramoto network.** For a coupling matrix `A`, natural frequencies `ω` and
phases `θ` of oscillators indexed by `V`, the vector with entries
`ω_i + ∑_j A_ij sin(θ_j - θ_i)`.

Source: introduced here, for the Kuramoto network (1) of T. Menara, G. Baggio, D. S. Bassett and
F. Pasqualetti, "Functional control of oscillator networks", Nature Communications 13 (2022),
4721, which is stated there for `n` oscillators with natural frequencies `ω_i ∈ ℝ`, phases
`θ_i ∈ S¹` and the weighted adjacency matrix `A` of an undirected graph. -/
noncomputable def kuramotoNetworkField [Fintype V] (A : Matrix V V ℝ) (ω θ : V → ℝ) : V → ℝ :=
  fun i => ω i + ∑ j, A i j * Real.sin (θ j - θ i)

/-- **Coupling matrix of edge weights.** For a multigraph whose edges `e` run from `tail e` to
`head e`, with weights `δ`, the matrix whose entry `(i, j)` is the sum of `δ_e` over the edges `e`
joining `i` and `j`, in either direction.

Source: introduced here, for the weights of T. Menara, G. Baggio, D. S. Bassett and
F. Pasqualetti, "Functional control of oscillator networks", Nature Communications 13 (2022),
4721, Eq. (3), which are stated there as the vector `δ` of the weights `A_ij`, `i < j`, of the
edges `(i, j)` of an undirected graph. -/
def edgeCouplingMatrix [Fintype E] [DecidableEq V] (head tail : E → V) (δ : E → ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun i j =>
    ∑ e, if (tail e = i ∧ head e = j) ∨ (head e = i ∧ tail e = j) then δ e else 0

/-- **Sine matrix of phase differences.** For phase differences `x` on the edges `E`, the
diagonal matrix `D(x) = diag(sin x_e)`.

Source: introduced here, for the matrix `D(x)` of T. Menara, G. Baggio, D. S. Bassett and
F. Pasqualetti, "Functional control of oscillator networks", Nature Communications 13 (2022),
4721, Eq. (3), which is stated there as the diagonal matrix of the sines of the phase differences
`x_ij = θ_j - θ_i` over the edges `(i, j)`, `i < j`, of an undirected graph. -/
noncomputable def phaseSineMatrix [DecidableEq E] (x : E → ℝ) : Matrix E E ℝ :=
  Matrix.diagonal fun e => Real.sin (x e)

/-- **Sign-adjusted incidence matrix.** For a matrix `B` with columns indexed by the edges `E` and
phase differences `x`, the matrix `B̄ = B diag(sign(sin x_e))`: the column of `e` is multiplied by
the sign of `sin x_e`, so it vanishes when `sin x_e = 0`.

Source: introduced here, for the matrix `B̄ = B sign(D(x))` of T. Menara, G. Baggio,
D. S. Bassett and F. Pasqualetti, "Functional control of oscillator networks", Nature
Communications 13 (2022), 4721, Results, "Feasible functional patterns in positive networks",
which is stated there for the oriented incidence matrix `B` of an undirected graph. -/
noncomputable def signedIncidenceMatrix [Fintype E] [DecidableEq E] (B : Matrix V E ℝ)
    (x : E → ℝ) : Matrix V E ℝ :=
  B * Matrix.diagonal fun e => Real.sign (Real.sin (x e))

/-- **Centered natural frequencies.** For natural frequencies `ω` of `n` oscillators, the vector
`ω̃` with entries `ω_i - (1/n) ∑_j ω_j`, with `x / 0` read as `0`.

Source: introduced here, for the vector `ω = [ω_1 - ω_mean ⋯ ω_n - ω_mean]ᵀ` of T. Menara,
G. Baggio, D. S. Bassett and F. Pasqualetti, "Functional control of oscillator networks", Nature
Communications 13 (2022), 4721, before Eq. (4), which is stated there for the mean
`ω_mean = (1/n) ∑_i ω_i` of the natural frequencies of `n` oscillators. -/
noncomputable def centeredFrequencies [Fintype V] (ω : V → ℝ) : V → ℝ :=
  fun i => ω i - (∑ j, ω j) / Fintype.card V

/-- **Directed Hamiltonian path in the graph of an incidence matrix.** For a matrix `M` with rows
indexed by the vertices `V` and columns by the edges `E`, an ordering `order` of the `k + 1`
vertices and edges `arcs i`, `i < k`: the column of `arcs i` is `1` at `order (i + 1)`, `-1` at
`order i` and `0` elsewhere. Reading each nonzero column of `M` as an arc from its `-1` entry to
its `+1` entry, the arcs `arcs 0, …, arcs (k - 1)` form a directed path through all the vertices,
in the order `order 0, …, order k`.

Source: introduced here, for the directed Hamiltonian paths of T. Menara, G. Baggio,
D. S. Bassett and F. Pasqualetti, "Functional control of oscillator networks", Nature
Communications 13 (2022), 4721, Results, condition (ii.a), which are stated there for the network
with incidence matrix `B̄`, as directed paths visiting all the oscillators exactly once. -/
def IsIncidenceHamiltonianPath [DecidableEq V] {k : ℕ} (M : Matrix V E ℝ)
    (order : Fin (k + 1) ≃ V) (arcs : Fin k → E) : Prop :=
  ∀ i v, M v (arcs i) = (if v = order i.succ then 1 else 0) - if v = order i.castSucc then 1 else 0

/-- **Optimal weight corrections.** For a matrix `B`, phase differences `x`, a target `w` and
current weights `δ`, a correction `α` is optimal when `B D(x) (δ + α) = w`, `δ + α ≥ 0`, and
`∑_e α_e² ≤ ∑_e β_e²` for every `β` with `B D(x) (δ + β) = w` and `δ + β ≥ 0`, where `D(x)` is
the sine matrix (`phaseSineMatrix`).

Source: introduced here, for the minimizers of Problem (11) of T. Menara, G. Baggio,
D. S. Bassett and F. Pasqualetti, "Functional control of oscillator networks", Nature
Communications 13 (2022), 4721, Results, "Optimal interventions for desired functional patterns",
which is stated there as minimizing `‖α‖₂` subject to `B D(x) (δ + α) = ω` and `δ + α ≥ 0`, for the
oriented incidence matrix `B` and the centered natural frequencies `ω`. -/
def IsOptimalWeightCorrection [Fintype E] [DecidableEq E] (B : Matrix V E ℝ) (x : E → ℝ)
    (w : V → ℝ) (δ α : E → ℝ) : Prop :=
  B *ᵥ (phaseSineMatrix x *ᵥ (δ + α)) = w ∧ 0 ≤ δ + α ∧
    ∀ β : E → ℝ, B *ᵥ (phaseSineMatrix x *ᵥ (δ + β)) = w → 0 ≤ δ + β →
      ∑ e, α e ^ 2 ≤ ∑ e, β e ^ 2

/-! ### Basic facts -/

section Basic

variable [Fintype E] [DecidableEq E]

private theorem phaseSineMatrix_mulVec (x δ : E → ℝ) :
    phaseSineMatrix x *ᵥ δ = fun e => Real.sin (x e) * δ e := by
  funext e
  simp [phaseSineMatrix, Matrix.mulVec_diagonal]

private theorem signedIncidenceMatrix_apply (B : Matrix V E ℝ) (x : E → ℝ) (v : V) (e : E) :
    signedIncidenceMatrix B x v e = B v e * Real.sign (Real.sin (x e)) := by
  simp [signedIncidenceMatrix, Matrix.mul_diagonal]

omit [DecidableEq E] in
/- A matrix times a vector is the combination of its columns. -/
private theorem mulVec_eq_sum_cols (B : Matrix V E ℝ) (y : E → ℝ) :
    B *ᵥ y = ∑ e, y e • fun v => B v e := by
  funext v
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/- `B D(x) δ` as a combination of columns. -/
private theorem mulVec_phaseSine_eq_sum (B : Matrix V E ℝ) (x δ : E → ℝ) :
    B *ᵥ (phaseSineMatrix x *ᵥ δ) = ∑ e, (Real.sin (x e) * δ e) • fun v => B v e := by
  rw [phaseSineMatrix_mulVec, mulVec_eq_sum_cols]

end Basic

private theorem sign_mul_abs (r : ℝ) : Real.sign r * |r| = r := by
  rcases lt_trichotomy r 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · rw [h, abs_zero, mul_zero]
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

private theorem div_abs_eq_sign (r : ℝ) : r / |r| = Real.sign r := by
  rcases lt_trichotomy r 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h, div_neg, div_self h.ne]
  · rw [h, abs_zero, div_zero, Real.sign_zero]
  · rw [Real.sign_of_pos h, abs_of_pos h, div_self h.ne']

private theorem sign_mul_self_eq_abs (r : ℝ) : Real.sign r * r = |r| := by
  rcases lt_trichotomy r 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · rw [h, abs_zero, mul_zero]
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

private theorem sign_mul_sign_of_ne_zero {r : ℝ} (h : r ≠ 0) : Real.sign r * Real.sign r = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero r h with h' | h' <;> rw [h'] <;> norm_num

/-- **The coupling matrix of edge weights is symmetric.** For a multigraph whose edges `e` run
from `tail e` to `head e`, with weights `δ`, the coupling matrix `A` (`edgeCouplingMatrix`)
satisfies `A_ij = A_ji` for all `i, j`.

Source: T. Menara, G. Baggio, D. S. Bassett and F. Pasqualetti, "Functional control of oscillator
networks", Nature Communications 13 (2022), 4721, Eq. (1), for the weighted adjacency matrix `A` of
an undirected graph. -/
theorem edgeCouplingMatrix_transpose [Fintype E] [DecidableEq V] (head tail : E → V)
    (δ : E → ℝ) : (edgeCouplingMatrix head tail δ)ᵀ = edgeCouplingMatrix head tail δ := by
  ext i j
  simp only [Matrix.transpose_apply, edgeCouplingMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs with h₁ h₂ h₂ <;> first | rfl | (exfalso; tauto)

section Incidence

variable [Fintype V] [Fintype E] [DecidableEq V] (head tail : E → V)

/- Every column of an oriented incidence matrix sums to zero. -/
private theorem sum_orientedIncidence_mulVec (y : E → ℝ) :
    ∑ v, (orientedIncidence head tail *ᵥ y) v = 0 := by
  simp only [Matrix.mulVec, dotProduct, orientedIncidence_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp

/- The contribution of one edge, from `a` to `b` with weight `d`, to the coupling term of `i`. -/
private theorem coupling_term (a b i : V) (d : ℝ) (f : V → ℝ) :
    ∑ j, (if (a = i ∧ b = j) ∨ (b = i ∧ a = j) then d else 0) * Real.sin (f j - f i) =
      -(((if b = i then 1 else 0) - if a = i then 1 else 0) * (Real.sin (f b - f a) * d)) := by
  by_cases ha : a = i <;> by_cases hb : b = i
  · subst ha; subst hb
    simp
  · subst ha
    simp only [true_and, hb, false_and, or_false, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  · subst hb
    simp only [ha, false_and, true_and, false_or, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← neg_sub (f b) (f a), Real.sin_neg]
    ring
  · simp [ha, hb]

/-- **Matrix form of the Kuramoto network.** Let a multigraph on the vertices `V` have edges `e`
from `tail e` to `head e` with weights `δ`, let `A` be its coupling matrix (`edgeCouplingMatrix`)
and `B` its oriented incidence matrix (`orientedIncidence head tail`, with `B_{head e, e} = 1` and
`B_{tail e, e} = -1`). Then for all natural frequencies `ω` and phases `θ`, the Kuramoto vector
field (`kuramotoNetworkField`) is `ω - B D(x) δ`, where `x_e = θ_{head e} - θ_{tail e}` and `D(x)`
is the sine matrix (`phaseSineMatrix`).

Source: T. Menara, G. Baggio, D. S. Bassett and F. Pasqualetti, "Functional control of
oscillator networks", Nature Communications 13 (2022), 4721, Methods, "Matrix form of Eq. (1)
and phase-locked solutions", for an undirected graph with edges `(i, j)`, `i < j`, oriented from
`i` to `j`. -/
theorem kuramotoNetworkField_edgeCouplingMatrix [DecidableEq E] (δ : E → ℝ) (ω θ : V → ℝ) :
    kuramotoNetworkField (edgeCouplingMatrix head tail δ) ω θ =
      ω - orientedIncidence head tail *ᵥ
        (phaseSineMatrix (fun e => θ (head e) - θ (tail e)) *ᵥ δ) := by
  funext i
  simp only [kuramotoNetworkField, edgeCouplingMatrix, Matrix.of_apply, Pi.sub_apply,
    phaseSineMatrix_mulVec, Matrix.mulVec, dotProduct, orientedIncidence_apply]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact coupling_term (tail e) (head e) i (δ e) θ

/-- **Phase-locked trajectories of a Kuramoto network.** Let a multigraph on a nonempty finite
set `V` of `n` vertices have edges `e` from `tail e` to `head e` with weights `δ`, coupling matrix
`A` (`edgeCouplingMatrix`) and oriented incidence matrix `B` (`orientedIncidence head tail`), let
`ω` be natural frequencies with mean `ω_mean = (1/n) ∑_i ω_i` and centered frequencies `ω̃`
(`centeredFrequencies`), and write `x(θ)_e = θ_{head e} - θ_{tail e}` and `D(x)` for the sine
matrix (`phaseSineMatrix`).

1. Let `θ` be a solution of the Kuramoto network `θ̇ = F(θ)`, where `F` is the vector field
   (`kuramotoNetworkField`) of `A` and `ω`, whose differences `θ_j(t) - θ_i(t)` do not depend on
   `t`. Then every oscillator rotates at `ω_mean`, `θ_i(t) = θ_i(0) + ω_mean t`; the differences
   `x = x(θ(0))` satisfy `B D(x) δ = ω̃`; and for all `i, j` the time averages
   `(1/T) ∫_0^T cos(θ_j(t) - θ_i(t)) dt` tend to `cos(θ_j(0) - θ_i(0))` as `T → ∞`.
2. Conversely, if `B D(x(θ₀)) δ = ω̃`, then `t ↦ θ₀ + ω_mean t` is a solution of the Kuramoto
   network, whose differences do not depend on `t`.

Source: T. Menara, G. Baggio, D. S. Bassett and F. Pasqualetti, "Functional control of oscillator
networks", Nature Communications 13 (2022), 4721, Results, Eqs. (2)–(4), and Methods, "Matrix form
of Eq. (1) and phase-locked solutions", for an undirected graph with edges `(i, j)`, `i < j`,
oriented from `i` to `j`, and the correlation coefficients `ρ_ij = ⟨cos(θ_j(t) - θ_i(t))⟩_t` of Eq.
(2). -/
theorem kuramoto_phaseLocked [Nonempty V] [DecidableEq E] (δ : E → ℝ) (ω : V → ℝ) :
    (∀ θ : ℝ → V → ℝ,
      (∀ t, HasDerivAt θ (kuramotoNetworkField (edgeCouplingMatrix head tail δ) ω (θ t)) t) →
      (∀ t i j, θ t j - θ t i = θ 0 j - θ 0 i) →
        (∀ t i, θ t i = θ 0 i + (∑ j, ω j) / Fintype.card V * t) ∧
        orientedIncidence head tail *ᵥ
            (phaseSineMatrix (fun e => θ 0 (head e) - θ 0 (tail e)) *ᵥ δ) =
          centeredFrequencies ω ∧
        ∀ i j, Tendsto (fun T => (∫ t in (0 : ℝ)..T, Real.cos (θ t j - θ t i)) / T) atTop
          (𝓝 (Real.cos (θ 0 j - θ 0 i)))) ∧
    ∀ θ₀ : V → ℝ, orientedIncidence head tail *ᵥ
        (phaseSineMatrix (fun e => θ₀ (head e) - θ₀ (tail e)) *ᵥ δ) = centeredFrequencies ω →
      ∀ t, HasDerivAt (fun s i => θ₀ i + (∑ j, ω j) / Fintype.card V * s)
        (kuramotoNetworkField (edgeCouplingMatrix head tail δ) ω
          (fun i => θ₀ i + (∑ j, ω j) / Fintype.card V * t)) t := by
  set m := (∑ j, ω j) / Fintype.card V with hm
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hfield := kuramotoNetworkField_edgeCouplingMatrix head tail δ ω
  refine ⟨fun θ hsol hlock => ?_, fun θ₀ heq t => ?_⟩
  · -- the field along the trajectory is constant
    set c := kuramotoNetworkField (edgeCouplingMatrix head tail δ) ω (θ 0) with hc
    have hx : ∀ t, (fun e => θ t (head e) - θ t (tail e)) = fun e => θ 0 (head e) - θ 0 (tail e) :=
      fun t => funext fun e => hlock t (tail e) (head e)
    have hconst : ∀ t, kuramotoNetworkField (edgeCouplingMatrix head tail δ) ω (θ t) = c := by
      intro t
      rw [hc, hfield, hfield, hx t]
    have hd : ∀ s, HasDerivAt (fun s => θ s - s • c) 0 s := fun s => by
      have := (hsol s).sub ((hasDerivAt_id s).smul_const c)
      rwa [hconst s, one_smul, sub_self] at this
    have hlin : ∀ t i, θ t i = θ 0 i + c i * t := by
      intro t i
      have := congrFun (is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
        (fun s => (hd s).deriv) t 0) i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zero_mul, sub_zero] at this
      linarith
    -- all oscillators rotate at the same rate, the mean frequency
    have hceq : ∀ i j, c j = c i := by
      intro i j
      have := hlock 1 i j
      rw [hlin 1 i, hlin 1 j] at this
      linarith
    have hsum : ∑ i, c i = ∑ i, ω i := by
      rw [hc, hfield]
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_orientedIncidence_mulVec, sub_zero]
    obtain ⟨i₀⟩ := ‹Nonempty V›
    have hci : ∀ i, c i = m := by
      intro i
      have h1 : ∑ i, c i = Fintype.card V * c i₀ := by
        rw [Finset.sum_congr rfl fun j _ => hceq i₀ j, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
      rw [hceq i₀ i, hm, eq_div_iff hcard, mul_comm, ← h1, hsum]
    refine ⟨fun t i => by rw [hlin t i, hci i], ?_, fun i j => ?_⟩
    · have h0 : c = ω - orientedIncidence head tail *ᵥ
          (phaseSineMatrix (fun e => θ 0 (head e) - θ 0 (tail e)) *ᵥ δ) := by rw [hc, hfield]
      funext i
      have := congrFun h0 i
      simp only [Pi.sub_apply, hci i] at this
      simp only [centeredFrequencies, ← hm]
      linarith
    · have hint : (fun T => (∫ t in (0 : ℝ)..T, Real.cos (θ t j - θ t i)) / T) =ᶠ[atTop]
          fun _ => Real.cos (θ 0 j - θ 0 i) := by
        filter_upwards [eventually_gt_atTop 0] with T hT
        have hfun : (fun t => Real.cos (θ t j - θ t i)) = fun _ => Real.cos (θ 0 j - θ 0 i) :=
          funext fun t => by rw [hlock t i j]
        rw [hfun, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
          mul_div_cancel_left₀ _ hT.ne']
      exact tendsto_const_nhds.congr' hint.symm
  · -- the explicit trajectory
    have hval : kuramotoNetworkField (edgeCouplingMatrix head tail δ) ω
        (fun i => θ₀ i + m * t) = (1 : ℝ) • fun _ => m := by
      have hx : (fun e => (θ₀ (head e) + m * t) - (θ₀ (tail e) + m * t)) =
          fun e => θ₀ (head e) - θ₀ (tail e) := funext fun e => by ring
      rw [hfield, hx, heq, one_smul]
      funext i
      simp only [Pi.sub_apply, centeredFrequencies, ← hm]
      ring
    have hfun : (fun s i => θ₀ i + m * s) = fun s => θ₀ + s • fun _ : V => m := by
      funext s i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hval, hfun]
    exact ((hasDerivAt_id t).smul_const fun _ : V => m).const_add θ₀

end Incidence

/-! ### The cone criterion -/

section Cone

variable [Fintype E] [DecidableEq E]

/-- **Nonnegative weights exist exactly for targets in the cone of the signed columns.** Let `B`
be a real matrix with rows indexed by `V` and columns by the edges `E`, for example the oriented
incidence matrix of a graph, let `x` be phase differences on the edges, `D(x)` the sine matrix
(`phaseSineMatrix`) and `B̄ = B sign(D(x))` the sign-adjusted matrix (`signedIncidenceMatrix`).
Then for every target `w`, in particular the centered natural frequencies, there are weights
`δ ≥ 0` with `B D(x) δ = w` if and only if `w` lies in the convex cone generated by the columns of
`B̄` (`PointedCone.hull`).

Source: T. Menara, G. Baggio, D. S. Bassett and F. Pasqualetti, "Functional control of oscillator
networks", Nature Communications 13 (2022), 4721, Results, "Feasible functional patterns in positive
networks", for Problem (5), with `B` the oriented incidence matrix of an undirected graph and `w`
the centered natural frequencies. -/
theorem exists_nonneg_weights_iff_mem_hull (B : Matrix V E ℝ) (x : E → ℝ) (w : V → ℝ) :
    (∃ δ : E → ℝ, 0 ≤ δ ∧ B *ᵥ (phaseSineMatrix x *ᵥ δ) = w) ↔
      w ∈ PointedCone.hull ℝ (Set.range fun e v => signedIncidenceMatrix B x v e) := by
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    rw [mulVec_phaseSine_eq_sum]
    have hterm : ∀ e, (Real.sin (x e) * δ e) • (fun v => B v e) =
        (|Real.sin (x e)| * δ e) • fun v => signedIncidenceMatrix B x v e := by
      intro e
      funext v
      simp only [Pi.smul_apply, smul_eq_mul, signedIncidenceMatrix_apply]
      have := sign_mul_abs (Real.sin (x e))
      calc Real.sin (x e) * δ e * B v e =
            (Real.sign (Real.sin (x e)) * |Real.sin (x e)|) * δ e * B v e := by rw [this]
        _ = |Real.sin (x e)| * δ e * (B v e * Real.sign (Real.sin (x e))) := by ring
    rw [Finset.sum_congr rfl fun e _ => hterm e]
    refine Submodule.sum_mem _ fun e _ => ?_
    have hc : 0 ≤ |Real.sin (x e)| * δ e := mul_nonneg (abs_nonneg _) (hδ e)
    have hmem : (fun v => signedIncidenceMatrix B x v e) ∈
        PointedCone.hull ℝ (Set.range fun e v => signedIncidenceMatrix B x v e) :=
      Submodule.subset_span ⟨e, rfl⟩
    exact Submodule.smul_mem _ (⟨_, hc⟩ : {c : ℝ // 0 ≤ c}) hmem
  · intro hw
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun {c : ℝ // 0 ≤ c}).1 hw
    refine ⟨fun e => (c e : ℝ) / |Real.sin (x e)|,
      fun e => div_nonneg (c e).2 (abs_nonneg _), ?_⟩
    have hcs : ∀ e, (c e) • (fun v => signedIncidenceMatrix B x v e) =
        (c e : ℝ) • fun v => signedIncidenceMatrix B x v e := fun e => rfl
    rw [mulVec_phaseSine_eq_sum, ← hc]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hcs e]
    funext v
    simp only [Pi.smul_apply, smul_eq_mul, signedIncidenceMatrix_apply]
    rw [← div_abs_eq_sign]
    ring

/-- **Feasibility with nonnegative weights depends only on the signs of the sines.** Let `B` be a
real matrix with rows indexed by `V` and columns by the edges `E`, `w` a target, and `x`, `x'`
phase differences with `sign(sin x'_e) = sign(sin x_e)` for every edge `e`. Then there are
weights `δ ≥ 0` with `B D(x) δ = w` if and only if there are weights `δ' ≥ 0` with
`B D(x') δ' = w`, where `D` is the sine matrix (`phaseSineMatrix`).

Source: T. Menara, G. Baggio, D. S. Bassett and F. Pasqualetti, "Functional control of oscillator
networks", Nature Communications 13 (2022), 4721, Results, "Feasible functional patterns in positive
networks", for Problem (5), with `B` the oriented incidence matrix of an undirected graph and `w`
the centered natural frequencies. -/
theorem exists_nonneg_weights_iff_of_sign_eq (B : Matrix V E ℝ) (w : V → ℝ) {x x' : E → ℝ}
    (hsign : ∀ e, Real.sign (Real.sin (x' e)) = Real.sign (Real.sin (x e))) :
    (∃ δ : E → ℝ, 0 ≤ δ ∧ B *ᵥ (phaseSineMatrix x *ᵥ δ) = w) ↔
      ∃ δ' : E → ℝ, 0 ≤ δ' ∧ B *ᵥ (phaseSineMatrix x' *ᵥ δ') = w := by
  have hB : signedIncidenceMatrix B x' = signedIncidenceMatrix B x := by
    ext v e
    rw [signedIncidenceMatrix_apply, signedIncidenceMatrix_apply, hsign e]
  rw [exists_nonneg_weights_iff_mem_hull, exists_nonneg_weights_iff_mem_hull, hB]

end Cone


/-! ### Sufficient conditions -/

section Sufficient

variable [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
private theorem dotProduct_smul_col (B : Matrix V E ℝ) [Fintype V] (w : V → ℝ) (r : ℝ) (e : E) :
    (w ⬝ᵥ r • fun v => B v e) = r * (w ⬝ᵥ fun v => B v e) := by
  rw [dotProduct_smul, smul_eq_mul]

omit [Fintype E] in
/- The matrix `B_{:,S} D_{S,S}(x)` has entries `B_{v,e} sin x_e`. -/
private theorem submatrix_mul_phaseSine_apply (B : Matrix V E ℝ) (x : E → ℝ) (S : Finset E)
    (v : V) (e : S) :
    (B.submatrix id ((↑) : S → E) * (phaseSineMatrix x).submatrix ((↑) : S → E) (↑)) v e =
      B v e * Real.sin (x e) := by
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, phaseSineMatrix, Matrix.diagonal_apply,
    mul_ite, mul_zero, Subtype.val_inj, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Positive weights on an obtuse set of edges.** Let `B` be a real matrix with rows indexed by
`V` and columns by the edges `E`, for example the oriented incidence matrix of a graph, `x` phase
differences on the edges, `w` a target, for example the centered natural frequencies, and `S` a set
of edges such that

(a) `sin x_e sin x_e' (B_{:,e} ⬝ B_{:,e'}) ≤ 0` for all distinct `e, e' ∈ S` with nonzero sines,
(b) `(w ⬝ B_{:,e}) sin x_e > 0` for every `e ∈ S`, and
(c) `w` lies in the range of `B_{:,S}`, the columns of `B` in `S`.

Let `C = B_{:,S} D_{S,S}(x)`, where `D(x)` is the sine matrix (`phaseSineMatrix`). Then `Cᵀ C` is
invertible, and `X = (Cᵀ C)⁻¹ Cᵀ` satisfies the four Penrose equations `C X C = C`, `X C X = X`,
`(C X)ᵀ = C X` and `(X C)ᵀ = X C`, which characterize the Moore–Penrose pseudoinverse `C†` of
`C`; `δ_S = X w` is the unique solution of `C δ_S = w` and is entrywise positive; and the weights
`δ` equal to `δ_S` on `S` and to `0` elsewhere satisfy `δ ≥ 0` and `B D(x) δ = w`.

Source: T. Menara, G. Baggio, D. S. Bassett and F. Pasqualetti, "Functional control of oscillator
networks", Nature Communications 13 (2022), 4721, Results, "Feasible functional patterns in positive
networks", conditions (i.a)–(i.c) and Eq. (6), for Problem (5), with `B` the oriented incidence
matrix of an undirected graph and `w` the centered natural frequencies. -/
theorem exists_nonneg_weights_of_obtuse [Fintype V] (B : Matrix V E ℝ) (x : E → ℝ) (w : V → ℝ)
    (S : Finset E)
    (ha : ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → Real.sin (x e) ≠ 0 → Real.sin (x e') ≠ 0 →
      Real.sin (x e) * Real.sin (x e') * ((fun v => B v e) ⬝ᵥ fun v => B v e') ≤ 0)
    (hb : ∀ e ∈ S, 0 < (w ⬝ᵥ fun v => B v e) * Real.sin (x e))
    (hc : w ∈ LinearMap.range (B.submatrix id ((↑) : S → E)).mulVecLin) :
    let C : Matrix V S ℝ :=
      B.submatrix id ((↑) : S → E) * (phaseSineMatrix x).submatrix ((↑) : S → E) ((↑) : S → E)
    let X : Matrix S V ℝ := (Cᵀ * C)⁻¹ * Cᵀ
    IsUnit (Cᵀ * C) ∧
      (C * X * C = C ∧ X * C * X = X ∧ (C * X)ᵀ = C * X ∧ (X * C)ᵀ = X * C) ∧
      C *ᵥ (X *ᵥ w) = w ∧ (∀ e, 0 < (X *ᵥ w) e) ∧ (∀ d : S → ℝ, C *ᵥ d = w → d = X *ᵥ w) ∧
      ∃ δ : E → ℝ, 0 ≤ δ ∧ (∀ e (he : e ∈ S), δ e = (X *ᵥ w) ⟨e, he⟩) ∧
        (∀ e ∉ S, δ e = 0) ∧ B *ᵥ (phaseSineMatrix x *ᵥ δ) = w := by
  intro C X
  have hC : ∀ v (e : S), C v e = B v e * Real.sin (x e) :=
    submatrix_mul_phaseSine_apply B x S
  have hs : ∀ e ∈ S, Real.sin (x e) ≠ 0 := fun e he h => by
    have := hb e he
    rw [h, mul_zero] at this
    exact lt_irrefl _ this
  -- the columns of `C`
  set col : S → V → ℝ := fun e v => C v e with hcol
  have hcol_eq : ∀ e : S, col e = Real.sin (x e) • fun v => B v e := fun e => by
    funext v; simp [hcol, hC, mul_comm]
  have hobt : ∀ e e' : S, e ≠ e' → col e ⬝ᵥ col e' ≤ 0 := fun e e' hne => by
    rw [hcol_eq, hcol_eq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    exact ha e e.2 e' e'.2 (fun h => hne (Subtype.ext h)) (hs e e.2) (hs e' e'.2)
  have hpos : ∀ e : S, 0 < w ⬝ᵥ col e := fun e => by
    rw [hcol_eq, dotProduct_smul_col, mul_comm]
    exact hb e e.2
  have hli := linearIndependent_of_dotProduct_nonpos hobt hpos
  have hCsum : ∀ d : S → ℝ, C *ᵥ d = ∑ e, d e • col e := fun d => mulVec_eq_sum_cols C d
  have hCinj : Function.Injective C.mulVec := by
    intro d₁ d₂ h
    have h0 : ∑ e, (d₁ - d₂) e • col e = 0 := by
      rw [← hCsum, Matrix.mulVec_sub, h, sub_self]
    have := Fintype.linearIndependent_iff.1 hli _ h0
    funext e
    exact sub_eq_zero.1 (this e)
  -- a solution from (c)
  obtain ⟨a, ha'⟩ := hc
  have ha'' : B.submatrix id ((↑) : S → E) *ᵥ a = w := ha'
  set d₀ : S → ℝ := fun e => a e / Real.sin (x e) with hd₀
  have hd₀sol : C *ᵥ d₀ = w := by
    rw [hCsum, ← ha'', mulVec_eq_sum_cols]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hcol_eq, smul_smul, hd₀, div_mul_cancel₀ _ (hs e e.2)]
    rfl
  -- `Cᵀ C` is invertible
  have hunit : IsUnit (Cᵀ * C) := by
    refine Matrix.mulVec_injective_iff_isUnit.1 fun d₁ d₂ h => hCinj ?_
    have hz : (Cᵀ * C) *ᵥ (d₁ - d₂) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
    have hdot : (C *ᵥ (d₁ - d₂)) ⬝ᵥ (C *ᵥ (d₁ - d₂)) = 0 := by
      have := congrArg (fun y => (d₁ - d₂) ⬝ᵥ y) hz
      rw [dotProduct_zero, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose] at this
      exact this
    have := dotProduct_self_eq_zero.1 hdot
    rw [Matrix.mulVec_sub, sub_eq_zero] at this
    exact this
  have hdet : IsUnit (Cᵀ * C).det := (Matrix.isUnit_iff_isUnit_det _).1 hunit
  have hformula : X *ᵥ w = d₀ := by
    change ((Cᵀ * C)⁻¹ * Cᵀ) *ᵥ w = d₀
    rw [← Matrix.mulVec_mulVec, ← hd₀sol, Matrix.mulVec_mulVec d₀ Cᵀ C,
      Matrix.mulVec_mulVec d₀ (Cᵀ * C)⁻¹ (Cᵀ * C), Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec]
  have hd₀pos : ∀ e, 0 < d₀ e := fun e =>
    pos_of_sum_smul_eq_of_dotProduct_nonpos hobt hpos ((hCsum d₀).symm.trans hd₀sol) e
  -- the Penrose equations
  have hXC : X * C = 1 := by
    change (Cᵀ * C)⁻¹ * Cᵀ * C = 1
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]
  have hCX : (C * X)ᵀ = C * X := by
    change (C * ((Cᵀ * C)⁻¹ * Cᵀ))ᵀ = C * ((Cᵀ * C)⁻¹ * Cᵀ)
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
      Matrix.mul_assoc]
  refine ⟨hunit, ⟨by rw [Matrix.mul_assoc, hXC, Matrix.mul_one], by rw [hXC, Matrix.one_mul],
    hCX, by rw [hXC, Matrix.transpose_one]⟩, by rw [hformula, hd₀sol],
    fun e => by rw [hformula]; exact hd₀pos e,
    fun d hd => by rw [hformula]; exact hCinj (hd.trans hd₀sol.symm), ?_⟩
  -- the extension by zero
  refine ⟨fun e => if he : e ∈ S then d₀ ⟨e, he⟩ else 0, fun e => ?_, fun e he => ?_,
    fun e he => ?_, ?_⟩
  · simp only [Pi.zero_apply]
    split_ifs with he
    · exact (hd₀pos _).le
    · exact le_rfl
  · simp [he, hformula]
  · simp [he]
  · rw [mulVec_phaseSine_eq_sum, ← hd₀sol, hCsum]
    rw [← Finset.sum_subset (Finset.subset_univ S) fun e _ he => by simp [he]]
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hcol_eq, smul_smul]
    simp only [e.2, ↓reduceDIte, Subtype.coe_eta]
    rw [mul_comm]

/-- **The Hamiltonian path condition is an ordering of the frequencies.** Let `B` be a real matrix
with rows indexed by `V` and columns by the edges `E`, `x` phase differences on the edges, and
let the graph of the sign-adjusted matrix `B̄ = B sign(D(x))` (`signedIncidenceMatrix`) contain the
directed Hamiltonian path `order 0 → order 1 → ⋯ → order k` through the arcs `arcs i`
(`IsIncidenceHamiltonianPath`). Then for natural frequencies `ω` with centered frequencies `ω̃`
(`centeredFrequencies`) and every `i`, `(ω̃ ⬝ B_{:,arcs i}) sin x_{arcs i} > 0` holds if and only
if `ω_{order i} < ω_{order (i + 1)}`.

Source: T. Menara, G. Baggio, D. S. Bassett and F. Pasqualetti, "Functional control of oscillator
networks", Nature Communications 13 (2022), 4721, Results, "Feasible functional patterns in positive
networks", after conditions (ii.a)–(ii.b), which states it after relabeling the oscillators so that
every arc `i → j` of the Hamiltonian path has `i < j`. -/
theorem hamiltonianPath_condition_iff [Fintype V] [DecidableEq V] (B : Matrix V E ℝ) (x : E → ℝ)
    (ω : V → ℝ) {k : ℕ} {order : Fin (k + 1) ≃ V} {arcs : Fin k → E}
    (hpath : IsIncidenceHamiltonianPath (signedIncidenceMatrix B x) order arcs) (i : Fin k) :
    0 < (centeredFrequencies ω ⬝ᵥ fun v => B v (arcs i)) * Real.sin (x (arcs i)) ↔
      ω (order i.castSucc) < ω (order i.succ) := by
  set s := Real.sin (x (arcs i)) with hs_def
  have hne : order i.succ ≠ order i.castSucc :=
    fun h => (Fin.castSucc_lt_succ (i := i)).ne' (order.injective h)
  have hcol : ∀ v, B v (arcs i) * Real.sign s =
      (if v = order i.succ then 1 else 0) - if v = order i.castSucc then 1 else 0 := fun v => by
    rw [← hpath i v, signedIncidenceMatrix_apply]
  have hs : s ≠ 0 := fun h => by
    have := hcol (order i.succ)
    rw [h, Real.sign_zero, mul_zero] at this
    simp [hne] at this
  have hB : ∀ v, B v (arcs i) =
      Real.sign s * ((if v = order i.succ then 1 else 0) - if v = order i.castSucc then 1 else 0) :=
    fun v => by
      rw [← hcol v, mul_comm, mul_assoc, sign_mul_sign_of_ne_zero hs, mul_one]
  have hdot0 : (centeredFrequencies ω ⬝ᵥ fun v => B v (arcs i)) =
      Real.sign s * (ω (order i.succ) - ω (order i.castSucc)) := by
    simp only [dotProduct, hB, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, centeredFrequencies]
    ring
  have hdot : (centeredFrequencies ω ⬝ᵥ fun v => B v (arcs i)) * s =
      |s| * (ω (order i.succ) - ω (order i.castSucc)) := by
    rw [hdot0, ← sign_mul_self_eq_abs]
    ring
  rw [hdot]
  have habs : 0 < |s| := abs_pos.2 hs
  constructor
  · intro h
    have := (pos_iff_pos_of_mul_pos h).1 habs
    linarith
  · intro h
    exact mul_pos habs (by linarith)

end Sufficient

section Hamiltonian

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (head tail : E → V)

/-- **Strictly positive weights from a Hamiltonian path.** Let a multigraph on the vertices `V` have
edges `e` from `tail e` to `head e` and oriented incidence matrix `B`
(`orientedIncidence head tail`), let `x` be phase differences on the edges and `ω` natural
frequencies with centered frequencies `ω̃` (`centeredFrequencies`). Suppose that the graph of the
sign-adjusted matrix `B̄ = B sign(D(x))` (`signedIncidenceMatrix`) contains a directed Hamiltonian
path `order 0 → order 1 → ⋯ → order k` through the arcs `arcs i` (`IsIncidenceHamiltonianPath`), and
that `(ω̃ ⬝ B_{:,arcs i}) sin x_{arcs i} > 0` for every arc of the path. Then there are weights `δ`
with `δ_e > 0` for every edge `e` and `B D(x) δ = ω̃`, where `D(x)` is the sine matrix
(`phaseSineMatrix`).

Source: T. Menara, G. Baggio, D. S. Bassett and F. Pasqualetti, "Functional control of oscillator
networks", Nature Communications 13 (2022), 4721, Results, "Feasible functional patterns in positive
networks", conditions (ii.a)–(ii.b), and Methods, "Existence of a strictly positive solution to
Problem 5", for the oriented incidence matrix of an undirected graph. -/
theorem exists_pos_weights_of_hamiltonianPath (x : E → ℝ) (ω : V → ℝ) {k : ℕ}
    {order : Fin (k + 1) ≃ V} {arcs : Fin k → E}
    (hpath : IsIncidenceHamiltonianPath
      (signedIncidenceMatrix (orientedIncidence head tail) x) order arcs)
    (hb : ∀ i, 0 < (centeredFrequencies ω ⬝ᵥ fun v => orientedIncidence head tail v (arcs i)) *
      Real.sin (x (arcs i))) :
    ∃ δ : E → ℝ, (∀ e, 0 < δ e) ∧
      orientedIncidence head tail *ᵥ (phaseSineMatrix x *ᵥ δ) = centeredFrequencies ω := by
  classical
  set B := orientedIncidence head tail with hB_def
  set w := centeredFrequencies ω with hw_def
  -- the path as a multigraph with edges `Fin k`
  set pHead : Fin k → V := fun i => order i.succ with hpHead
  set pTail : Fin k → V := fun i => order i.castSucc with hpTail
  have hloop : ∀ i, pHead i ≠ pTail i :=
    fun i h => (Fin.castSucc_lt_succ (i := i)).ne' (order.injective h)
  set P : Fin k → V → ℝ := fun i v => orientedIncidence pHead pTail v i with hP
  have hPcol : ∀ i v, signedIncidenceMatrix B x v (arcs i) = P i v := fun i v => by
    rw [hpath i v, hP]
    simp only [orientedIncidence_apply, hpHead, hpTail, @eq_comm V v]
  -- signs along the path
  set s : Fin k → ℝ := fun i => Real.sin (x (arcs i)) with hs_def
  have hs : ∀ i, s i ≠ 0 := fun i h => by
    have := hPcol i (order i.succ)
    rw [signedIncidenceMatrix_apply] at this
    have hne' : order i.castSucc ≠ order i.succ := fun h' => hloop i h'.symm
    have hval : P i (order i.succ) = 1 := by
      simp [hP, orientedIncidence_apply, hpHead, hpTail, hne']
    rw [hval] at this
    have h' : Real.sin (x (arcs i)) = 0 := h
    rw [h', Real.sign_zero, mul_zero] at this
    exact zero_ne_one this
  set c : Fin k → V → ℝ := fun i => s i • fun v => B v (arcs i) with hc_def
  have hcP : ∀ i, c i = |s i| • P i := fun i => by
    funext v
    have h1 := hPcol i v
    rw [signedIncidenceMatrix_apply] at h1
    simp only [hc_def, Pi.smul_apply, smul_eq_mul, ← h1]
    have := sign_mul_abs (s i)
    calc s i * B v (arcs i) = (Real.sign (s i) * |s i|) * B v (arcs i) := by rw [this]
      _ = |s i| * (B v (arcs i) * Real.sign (Real.sin (x (arcs i)))) := by
        rw [hs_def]; ring
  -- the path columns are pairwise obtuse
  have hPP : ∀ i j, i ≠ j → P i ⬝ᵥ P j ≤ 0 := fun i j hij => by
    have h1 : order i.succ ≠ order j.succ := fun h => hij (Fin.succ_injective _ (order.injective h))
    have h2 : order i.castSucc ≠ order j.castSucc :=
      fun h => hij (Fin.castSucc_injective _ (order.injective h))
    simp only [hP, dotProduct, orientedIncidence_apply, hpHead, hpTail, mul_sub, mul_ite, mul_one,
      mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, h1, h2]
    split_ifs <;> norm_num
  have hcc : ∀ i j, i ≠ j → c i ⬝ᵥ c j ≤ 0 := fun i j hij => by
    rw [hcP, hcP, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _)
      (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (hPP i j hij))
  have hwc : ∀ i, 0 < w ⬝ᵥ c i := fun i => by
    rw [hc_def, dotProduct_smul_col, mul_comm]
    exact hb i
  -- the off-path edges get a small weight `ε`
  set off : E → ℝ := Function.extend arcs (fun _ => (0 : ℝ)) fun _ => 1 with hoff
  set g := B *ᵥ (phaseSineMatrix x *ᵥ off) with hg
  set T := ∑ i, |g ⬝ᵥ c i| / (w ⬝ᵥ c i) with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (hwc i).le
  set ε := 1 / (T + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hεT : ε * (T + 1) = 1 := by rw [hε]; field_simp
  have hwε : ∀ i, 0 < (w - ε • g) ⬝ᵥ c i := fun i => by
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    have hai := hwc i
    have hle : |g ⬝ᵥ c i| / (w ⬝ᵥ c i) ≤ T :=
      Finset.single_le_sum (f := fun i => |g ⬝ᵥ c i| / (w ⬝ᵥ c i))
        (fun j _ => div_nonneg (abs_nonneg _) (hwc j).le) (Finset.mem_univ i)
    have h1 : |g ⬝ᵥ c i| ≤ T * (w ⬝ᵥ c i) := (div_le_iff₀ hai).1 hle
    have h2 : g ⬝ᵥ c i ≤ |g ⬝ᵥ c i| := le_abs_self _
    nlinarith [mul_le_mul_of_nonneg_left (h2.trans h1) hε0.le]
  -- the target `w - ε g` is a combination of the path columns
  have hconn : ∀ u v, (underlyingGraph pHead pTail).Reachable u v := by
    have h0 : ∀ j : Fin (k + 1), (underlyingGraph pHead pTail).Reachable (order 0) (order j) := by
      intro j
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih =>
        refine ih.trans (SimpleGraph.Adj.reachable ?_)
        exact (underlyingGraph_adj_of_ne pHead pTail (hloop j)).symm
    intro u v
    have hu := h0 (order.symm u)
    have hv := h0 (order.symm v)
    rw [Equiv.apply_symm_apply] at hu hv
    exact hu.symm.trans hv
  have hsumw : ∑ v, w v = 0 := by
    have hne : Nonempty V := ⟨order 0⟩
    have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp only [hw_def, centeredFrequencies, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  have hsumg : ∑ v, g v = 0 := sum_orientedIncidence_mulVec head tail _
  obtain ⟨a, ha⟩ : (w - ε • g) ∈ LinearMap.range (orientedIncidence pHead pTail).mulVecLin := by
    rw [mem_range_orientedIncidence_iff pHead pTail hloop]
    intro C
    induction C using SimpleGraph.ConnectedComponent.ind with
    | h u =>
      have hall : ∀ v, (underlyingGraph pHead pTail).connectedComponentMk v =
          (underlyingGraph pHead pTail).connectedComponentMk u :=
        fun v => SimpleGraph.ConnectedComponent.eq.2 (hconn v u)
      rw [Finset.filter_true_of_mem fun v _ => hall v]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hsumw, hsumg, mul_zero, sub_zero]
  have ha' : ∑ i, a i • P i = w - ε • g := by
    rw [← ha, Matrix.mulVecLin_apply]
    exact (mulVec_eq_sum_cols _ a).symm
  -- the path weights
  set coeff : Fin k → ℝ := fun i => a i / |s i| with hcoeff
  have hcomb : ∑ i, coeff i • c i = w - ε • g := by
    rw [← ha']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcP, smul_smul, hcoeff, div_mul_cancel₀ _ (abs_pos.2 (hs i)).ne']
  have hcoeff_pos : ∀ i, 0 < coeff i :=
    pos_of_sum_smul_eq_of_dotProduct_nonpos hcc hwε hcomb
  have harcs : Function.Injective arcs := by
    intro i j h
    have hne' : order i.castSucc ≠ order i.succ := fun h' => hloop i h'.symm
    have hval : P i (order i.succ) = 1 := by
      simp [hP, orientedIncidence_apply, hpHead, hpTail, hne']
    have hPij : P i = P j := funext fun v => by rw [← hPcol i v, ← hPcol j v, h]
    rw [hPij] at hval
    by_contra hij
    have h1 : order j.succ ≠ order i.succ := fun h' => hij (Fin.succ_injective _
      (order.injective h').symm)
    simp only [hP, orientedIncidence_apply, hpHead, hpTail, h1, ↓reduceIte, zero_sub] at hval
    split_ifs at hval <;> norm_num at hval
  set δH : E → ℝ := Function.extend arcs coeff fun _ => 0 with hδH
  refine ⟨δH + ε • off, fun e => ?_, ?_⟩
  · by_cases he : ∃ i, arcs i = e
    · obtain ⟨i, rfl⟩ := he
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hδH, hoff, harcs.extend_apply,
        mul_zero, add_zero]
      exact hcoeff_pos i
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hδH, hoff,
        Function.extend_apply' _ _ _ he, mul_one, zero_add]
      exact hε0
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, ← hg]
    have hH : B *ᵥ (phaseSineMatrix x *ᵥ δH) = ∑ i, coeff i • c i := by
      rw [mulVec_phaseSine_eq_sum]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image arcs)) fun e _ he => by
        have he' : ¬ ∃ i, arcs i = e := fun ⟨i, hi⟩ => he (Finset.mem_image.2 ⟨i, by simp, hi⟩)
        simp [hδH, Function.extend_apply' _ _ _ he']]
      rw [Finset.sum_image fun i _ j _ h => harcs h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hδH, harcs.extend_apply, hc_def, smul_smul, mul_comm]
    rw [hH, hcomb, sub_add_cancel]

end Hamiltonian

/-! ### The optimal correction -/

section Correction

variable [Fintype E] [DecidableEq E]

/-- **The optimal weight correction is a convex program with a unique minimizer.** Let `B` be a
real matrix with rows indexed by `V` and columns by the edges `E`, for example the oriented
incidence matrix of a graph, `x` phase differences on the edges, `w` a target, for example the
centered natural frequencies, and `δ` current weights. Then the set of corrections `α` with
`B D(x) (δ + α) = w` and `δ + α ≥ 0`, where `D(x)` is the sine matrix (`phaseSineMatrix`), is
convex and closed, and it is nonempty if and only if `w` lies in the convex cone generated by the
columns of `B̄ = B sign(D(x))` (`signedIncidenceMatrix`, `PointedCone.hull`); the objective
`α ↦ ∑_e α_e²` is strictly convex; and when the set is nonempty there is exactly one optimal
correction (`IsOptimalWeightCorrection`), a correction in the set minimizing `∑_e α_e²`.

Source: T. Menara, G. Baggio, D. S. Bassett and F. Pasqualetti, "Functional control of oscillator
networks", Nature Communications 13 (2022), 4721, Results, "Optimal interventions for desired
functional patterns", Problem (11), which states that the minimization problem (11) is convex, for
the oriented incidence matrix `B` of an undirected graph and the centered natural frequencies. -/
theorem existsUnique_isOptimalWeightCorrection (B : Matrix V E ℝ) (x : E → ℝ)
    (w : V → ℝ) (δ : E → ℝ) :
    Convex ℝ {α : E → ℝ | B *ᵥ (phaseSineMatrix x *ᵥ (δ + α)) = w ∧ 0 ≤ δ + α} ∧
    IsClosed {α : E → ℝ | B *ᵥ (phaseSineMatrix x *ᵥ (δ + α)) = w ∧ 0 ≤ δ + α} ∧
    StrictConvexOn ℝ Set.univ (fun α : E → ℝ => ∑ e, α e ^ 2) ∧
    ((∃ α : E → ℝ, B *ᵥ (phaseSineMatrix x *ᵥ (δ + α)) = w ∧ 0 ≤ δ + α) ↔
      w ∈ PointedCone.hull ℝ (Set.range fun e v => signedIncidenceMatrix B x v e)) ∧
    (w ∈ PointedCone.hull ℝ (Set.range fun e v => signedIncidenceMatrix B x v e) →
      ∃! α, IsOptimalWeightCorrection B x w δ α) := by
  set F := {α : E → ℝ | B *ᵥ (phaseSineMatrix x *ᵥ (δ + α)) = w ∧ 0 ≤ δ + α} with hF
  have hconv : Convex ℝ F := by
    intro α hα β hβ a b ha hb hab
    have hsplit : δ + (a • α + b • β) = a • (δ + α) + b • (δ + β) := by
      funext e
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (-δ e) * hab
    refine ⟨?_, ?_⟩
    · rw [hsplit, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_add,
        Matrix.mulVec_smul, Matrix.mulVec_smul, hα.1, hβ.1, ← add_smul, hab, one_smul]
    · rw [hsplit]
      exact add_nonneg (smul_nonneg ha hα.2) (smul_nonneg hb hβ.2)
  have hclosed : IsClosed F := by
    have hF' : F = {α : E → ℝ | B *ᵥ (phaseSineMatrix x *ᵥ (δ + α)) = w} ∩
        {α : E → ℝ | (0 : E → ℝ) ≤ δ + α} := rfl
    rw [hF']
    refine IsClosed.inter (isClosed_eq (f := fun α : E → ℝ => B *ᵥ (phaseSineMatrix x *ᵥ (δ + α)))
      (g := fun _ => w) ?_ continuous_const)
      (isClosed_le (f := fun _ : E → ℝ => (0 : E → ℝ)) (g := fun α => δ + α) continuous_const ?_)
    · exact continuous_const.matrix_mulVec
        (continuous_const.matrix_mulVec (continuous_const.add continuous_id))
    · exact continuous_const.add continuous_id
  have hfeas : (∃ α, α ∈ F) ↔
      w ∈ PointedCone.hull ℝ (Set.range fun e v => signedIncidenceMatrix B x v e) := by
    rw [← exists_nonneg_weights_iff_mem_hull]
    constructor
    · rintro ⟨α, hα⟩
      exact ⟨δ + α, hα.2, hα.1⟩
    · rintro ⟨δ', hδ', h⟩
      refine ⟨δ' - δ, ?_⟩
      change B *ᵥ (phaseSineMatrix x *ᵥ (δ + (δ' - δ))) = w ∧ 0 ≤ δ + (δ' - δ)
      rw [add_sub_cancel]
      exact ⟨h, hδ'⟩
  have hstrict : StrictConvexOn ℝ Set.univ (fun α : E → ℝ => ∑ e, α e ^ 2) := by
    refine ⟨convex_univ, fun α _ β _ hne a b ha hb hab => ?_⟩
    obtain ⟨e₀, he₀⟩ : ∃ e, α e ≠ β e := by
      by_contra h
      push Not at h
      exact hne (funext h)
    have hkey : ∀ e, a * α e ^ 2 + b * β e ^ 2 - (a * α e + b * β e) ^ 2 =
        a * b * (α e - β e) ^ 2 := fun e => by
      rw [show b = 1 - a by linarith]
      ring
    have hsq : 0 < (α e₀ - β e₀) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 he₀)))
    have hpos : 0 < ∑ e, a * b * (α e - β e) ^ 2 :=
      Finset.sum_pos' (fun e _ => by positivity)
        ⟨e₀, Finset.mem_univ _, mul_pos (mul_pos ha hb) hsq⟩
    have hsum : a * ∑ e, α e ^ 2 + b * ∑ e, β e ^ 2 - ∑ e, (a * α e + b * β e) ^ 2 =
        ∑ e, a * b * (α e - β e) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => hkey e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  refine ⟨hconv, hclosed, hstrict, hfeas, fun hw => ?_⟩
  obtain ⟨α₀, hα₀⟩ := hfeas.2 hw
  set R := ∑ e, α₀ e ^ 2 with hR
  set K := F ∩ {α : E → ℝ | ∑ e, α e ^ 2 ≤ R} with hK
  have hcont : Continuous fun α : E → ℝ => ∑ e, α e ^ 2 :=
    continuous_finsetSum _ fun e _ => (continuous_apply e).pow 2
  have hKc : IsCompact K := by
    have hbox := isCompact_univ_pi fun _ : E => isCompact_Icc (a := -(R + 1)) (b := R + 1)
    refine hbox.of_isClosed_subset
      (hclosed.inter (isClosed_le hcont continuous_const)) fun α hα e _ => ?_
    have hle : α e ^ 2 ≤ R := le_trans (Finset.single_le_sum (f := fun e => α e ^ 2)
      (fun e _ => sq_nonneg _) (Finset.mem_univ e)) hα.2
    have : |α e| ≤ R + 1 := by
      have hsq : α e ^ 2 ≤ (α e ^ 2 + 1) ^ 2 := by nlinarith [sq_nonneg (α e)]
      have h := abs_le_of_sq_le_sq' hsq (by positivity)
      exact (abs_le.2 h).trans (by linarith)
    exact abs_le.1 this
  have hα₀K : α₀ ∈ K := ⟨hα₀, show ∑ e, α₀ e ^ 2 ≤ R from le_rfl⟩
  obtain ⟨α', hα'K, hmin⟩ := hKc.exists_isMinOn ⟨α₀, hα₀K⟩ hcont.continuousOn
  have hopt : IsOptimalWeightCorrection B x w δ α' := by
    refine ⟨hα'K.1.1, hα'K.1.2, fun β hβ1 hβ2 => ?_⟩
    by_cases hβR : ∑ e, β e ^ 2 ≤ R
    · exact hmin ⟨⟨hβ1, hβ2⟩, hβR⟩
    · exact le_trans hα'K.2 (le_of_lt (not_le.1 hβR))
  refine ⟨α', hopt, fun β hβ => ?_⟩
  -- uniqueness: the midpoint of two optimal corrections would be better
  have h1 := hopt.2.2 β hβ.1 hβ.2.1
  have h2 := hβ.2.2 α' hopt.1 hopt.2.1
  have hmid : ((1 / 2 : ℝ) • β + (1 / 2 : ℝ) • α') ∈ F :=
    hconv ⟨hβ.1, hβ.2.1⟩ ⟨hopt.1, hopt.2.1⟩ (by norm_num) (by norm_num) (by norm_num)
  have h3 := hβ.2.2 _ hmid.1 hmid.2
  have hsq : ∑ e, ((1 / 2 : ℝ) • β + (1 / 2 : ℝ) • α') e ^ 2 =
      (∑ e, β e ^ 2) / 2 + (∑ e, α' e ^ 2) / 2 - (∑ e, (β e - α' e) ^ 2) / 4 := by
    rw [Finset.sum_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hdiff : ∑ e, (β e - α' e) ^ 2 = 0 := le_antisymm (by linarith)
    (Finset.sum_nonneg fun e _ => sq_nonneg _)
  funext e
  have := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => sq_nonneg (β e - α' e)).1 hdiff e
    (Finset.mem_univ e)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

end Correction

end Domains.Biology.Neuroscience.KuramotoPositiveCoupling
