/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EndpointMapMultigraph.AlgebraicConnectivity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Average consensus for weighted undirected multigraphs

For fixed endpoint maps and real edge weights, the consensus equation is the Euclidean-space
ODE `x' = -Lx` on the closed half-line, where `L` is the weighted graph Laplacian. Pairing
with any vector in the kernel of `L` gives a conserved quantity; the constant vector gives
conservation of the average. With nonnegative weights and at least one vertex, the Laplacian
Rayleigh bound controls the disagreement by `exp (-λ₂ * t)`, where `λ₂` is the algebraic
connectivity. On a loopless graph with positive weights, each component average is conserved,
and unequal component averages obstruct convergence to a constant state. If the graph is also
connected and has at least two vertices, trajectories converge to the constant vector at their
initial average, and each entry of the matrix exponential tends to `1 / |V|`.

## Reference

* R. Olfati-Saber and R. M. Murray, *Consensus Problems in Networks of Agents with Switching
  Topology and Time-Delays*, IEEE Transactions on Automatic Control 49(9), 1520–1533 (2004),
  protocol (A1) and Theorem 4, specialized to a fixed undirected graph.
-/

@[expose] public section

open Filter Matrix Set
open scoped InnerProductSpace Topology

namespace EndpointMapMultigraph

/-- **Vertex average.** The sum of the coordinates divided by the number of vertices.
On an empty vertex type the value is `0`, by the convention for division in `ℝ`. -/
noncomputable def vertexAverage {V : Type*} [Fintype V] (x : EuclideanSpace ℝ V) : ℝ :=
  (∑ i, x i) / (Fintype.card V : ℝ)

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **Weighted Laplacian trajectory.** For fixed endpoint maps `end₁`, `end₂` and weights `w`,
the path `x` solves `x' = -Lx` on `[0, ∞)`, with the derivative taken within that closed
half-line. Here `L` is the Euclidean-space operator of the weighted Laplacian matrix. -/
def IsLaplacianFlow (end₁ end₂ : E → V) (w : E → ℝ) (x : ℝ → EuclideanSpace ℝ V) : Prop :=
  ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt x (-(toEuclideanLin (laplacian end₁ end₂ w) (x t))) (Ici 0) t

private theorem eq_initial_of_hasDerivWithinAt_zero {f : ℝ → ℝ}
    (hf : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f 0 (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    f t = f 0 := by
  have hc : ContinuousOn f (Ici (0 : ℝ)) := fun u hu ↦ (hf u hu).continuousWithinAt
  have hd (u : ℝ) (hu : u ∈ interior (Ici (0 : ℝ))) :
      HasDerivWithinAt f 0 (interior (Ici (0 : ℝ))) u :=
    (hf u (interior_subset hu)).mono interior_subset
  have h₁ := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ)) hc hd
    (fun _ _ ↦ le_rfl)
  have h₂ := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0 : ℝ)) hc hd
    (fun _ _ ↦ le_rfl)
  exact le_antisymm (h₂ le_rfl ht ht) (h₁ le_rfl ht ht)

/-- **Conservation against the Laplacian kernel.** If `x` solves the weighted Laplacian
flow on `[0, ∞)` and `Lz = 0`, then the Euclidean inner product of `z` and `x t` equals
its initial value for every `t ≥ 0`. No connectivity or sign assumption is needed. -/
theorem IsLaplacianFlow.inner_eq_initial {end₁ end₂ : E → V} {w : E → ℝ}
    {x : ℝ → EuclideanSpace ℝ V} (hx : IsLaplacianFlow end₁ end₂ w x)
    (z : EuclideanSpace ℝ V) (hz : toEuclideanLin (laplacian end₁ end₂ w) z = 0)
    {t : ℝ} (ht : 0 ≤ t) : ⟪z, x t⟫_ℝ = ⟪z, x 0⟫_ℝ := by
  apply eq_initial_of_hasDerivWithinAt_zero (t := t) _ ht
  intro u hu
  have hz' : ⟪z, -(toEuclideanLin (laplacian end₁ end₂ w) (x u))⟫_ℝ = 0 := by
    rw [inner_neg_right, ← isSymmetric_toEuclideanLin_laplacian end₁ end₂ w z (x u), hz]
    simp
  have hconst : HasDerivWithinAt (fun _ : ℝ ↦ z) 0 (Ici (0 : ℝ)) u :=
    (hasDerivAt_const u z).hasDerivWithinAt
  simpa [hz'] using (HasDerivWithinAt.inner ℝ hconst (hx u hu))

/-- **Conservation of the vertex average.** The average of any weighted Laplacian trajectory
at time `t ≥ 0` equals the average of the initial state. -/
theorem IsLaplacianFlow.vertexAverage_eq_initial {end₁ end₂ : E → V} {w : E → ℝ}
    {x : ℝ → EuclideanSpace ℝ V} (hx : IsLaplacianFlow end₁ end₂ w x)
    {t : ℝ} (ht : 0 ≤ t) : vertexAverage (x t) = vertexAverage (x 0) := by
  let one : EuclideanSpace ℝ V := WithLp.toLp 2 (1 : V → ℝ)
  have hL : toEuclideanLin (laplacian end₁ end₂ w) one = 0 := by
    simp [one, Matrix.toLpLin_toLp, laplacian_mulVec_one]
  have hsum (u : ℝ) : ⟪one, x u⟫_ℝ = ∑ i, x u i := by
    simpa [one, dotProduct] using
      (EuclideanSpace.inner_toLp_toLp (1 : V → ℝ) (WithLp.ofLp (x u)))
  have h := hx.inner_eq_initial one hL ht
  simp only [hsum] at h
  simp only [vertexAverage, h]

/-- **Connected-component average.** Average the coordinates on the component of `a` in
the undirected graph given by the endpoint maps. -/
noncomputable def componentAverage (end₁ end₂ : E → V) (a : V) (x : EuclideanSpace ℝ V) : ℝ := by
  classical
  let C := Finset.univ.filter fun i ↦ (underlyingGraph end₁ end₂).Reachable a i
  exact (∑ i ∈ C, x i) / (C.card : ℝ)

/-- **Conservation on each connected component.** For positive edge weights on a loopless
multigraph, the average on the component of any vertex is conserved along the Laplacian
flow on `[0, ∞)`, whether or not the whole graph is connected. -/
theorem IsLaplacianFlow.componentAverage_eq_initial {end₁ end₂ : E → V} {w : E → ℝ}
    {x : ℝ → EuclideanSpace ℝ V} (hx : IsLaplacianFlow end₁ end₂ w x)
    (hw : ∀ e, 0 < w e) (hloop : ∀ e, end₁ e ≠ end₂ e) (a : V) {t : ℝ} (ht : 0 ≤ t) :
    componentAverage end₁ end₂ a (x t) = componentAverage end₁ end₂ a (x 0) := by
  classical
  let G := underlyingGraph end₁ end₂
  let C := Finset.univ.filter fun i ↦ G.Reachable a i
  let c : V → ℝ := fun i ↦ if G.Reachable a i then 1 else 0
  let z : EuclideanSpace ℝ V := WithLp.toLp 2 c
  have hc : laplacian end₁ end₂ w *ᵥ c = 0 := by
    apply (laplacian_mulVec_eq_zero_iff end₁ end₂ hw hloop c).2
    intro i j hij
    have heq : G.Reachable a i ↔ G.Reachable a j :=
      ⟨fun h ↦ h.trans hij, fun h ↦ h.trans hij.symm⟩
    simp only [c, heq]
  have hz : toEuclideanLin (laplacian end₁ end₂ w) z = 0 := by
    simp [z, Matrix.toLpLin_toLp, hc]
  have hp (u : ℝ) : ⟪z, x u⟫_ℝ = ∑ i ∈ C, x u i := by
    simpa [z, c, C, dotProduct, Finset.sum_filter, mul_ite] using
      (EuclideanSpace.inner_toLp_toLp c (WithLp.ofLp (x u)))
  have hp' := congrArg (fun y : ℝ ↦ y / (C.card : ℝ)) (hx.inner_eq_initial z hz ht)
  simpa only [componentAverage, hp] using hp'

/-- **Constant state at the vertex average.** Every coordinate equals the average of `x`. -/
noncomputable def averageConsensusVector {V : Type*} [Fintype V]
    (x : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (fun _ ↦ vertexAverage x)

private theorem norm_bound_of_energy {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {y dy : ℝ → X} {rate t : ℝ}
    (hy : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt y (dy u) (Ici 0) u)
    (hdy : ∀ u ∈ Ici (0 : ℝ), ⟪y u, dy u⟫_ℝ ≤ -rate * ‖y u‖ ^ 2) (ht : 0 ≤ t) :
    ‖y t‖ ≤ Real.exp (-rate * t) * ‖y 0‖ := by
  let scale : ℝ → ℝ := fun u ↦ Real.exp (2 * rate * u)
  let energy : ℝ → ℝ := fun u ↦ scale u * ‖y u‖ ^ 2
  let derivEnergy := fun u ↦ 2 * scale u * (rate * ‖y u‖ ^ 2 + ⟪y u, dy u⟫_ℝ)
  have hscale (u : ℝ) : HasDerivAt scale (2 * rate * scale u) u := by
    have hlin := (hasDerivAt_id u).const_mul (2 * rate)
    simpa [scale, Function.comp_def, mul_comm] using
      (Real.hasDerivAt_exp (2 * rate * u)).comp u hlin
  have hd (u : ℝ) (hu : u ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt energy (derivEnergy u) (Ici 0) u := by
    convert ((hscale u).hasDerivWithinAt.mul (hy u hu).norm_sq) using 1
    dsimp [derivEnergy]
    ring
  have hmono : AntitoneOn energy (Ici (0 : ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0 : ℝ))
      (fun u hu ↦ (hd u hu).continuousWithinAt)
      (fun u hu ↦ (hd u (interior_subset hu)).mono interior_subset) ?_
    intro u hu
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (Real.exp_nonneg _))
      (by linarith [hdy u (interior_subset hu)])
  have h := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
  change scale t * ‖y t‖ ^ 2 ≤ scale 0 * ‖y 0‖ ^ 2 at h
  have h0 : scale 0 = 1 := by simp [scale]
  have hcancel : (Real.exp (-rate * t)) ^ 2 * scale t = 1 := by
    dsimp only [scale]
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    rw [show -rate * t + -rate * t + 2 * rate * t = 0 by ring, Real.exp_zero]
  rw [h0, one_mul] at h
  have hsq := mul_le_mul_of_nonneg_left h (sq_nonneg (Real.exp (-rate * t)))
  rw [← mul_assoc, hcancel, one_mul, ← mul_pow] at hsq
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))).1 hsq

/-- **Disagreement decay at the Laplacian spectral rate.** Let `x` solve the weighted
Laplacian flow on the closed half-line, with nonnegative weights and at least one vertex.
At time `t ≥ 0` the Euclidean distance to the constant state at the initial average is at
most `exp (-λ₂ * t)` times its initial value, where `λ₂` is the algebraic connectivity. -/
theorem IsLaplacianFlow.norm_sub_averageConsensusVector_le {end₁ end₂ : E → V} {w : E → ℝ}
    {x : ℝ → EuclideanSpace ℝ V} (hx : IsLaplacianFlow end₁ end₂ w x)
    (hw : 0 ≤ w) (hV : 0 < Fintype.card V) {t : ℝ} (ht : 0 ≤ t) :
    ‖x t - averageConsensusVector (x 0)‖ ≤
      Real.exp (-algebraicConnectivity end₁ end₂ w * t) * ‖x 0 - averageConsensusVector (x 0)‖ := by
  let L := laplacian end₁ end₂ w
  let T := toEuclideanLin L
  let q := averageConsensusVector (x 0)
  let y := fun u ↦ x u - q
  let rate := algebraicConnectivity end₁ end₂ w
  have hTq : T q = 0 := by
    have hq : q = WithLp.toLp 2 (vertexAverage (x 0) • (1 : V → ℝ)) := by
      ext i
      simp [q, averageConsensusVector]
    rw [hq]
    dsimp only [T, L]
    rw [Matrix.toLpLin_toLp]
    change (WithLp.toLp 2
      (laplacian end₁ end₂ w *ᵥ (vertexAverage (x 0) • (1 : V → ℝ)))) = 0
    rw [Matrix.mulVec_smul, laplacian_mulVec_one]
    simp
  have hy (u : ℝ) (hu : u ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt y (-(T (y u))) (Ici 0) u := by
    simpa [y, T, L, map_sub, hTq] using (hx u hu).sub_const q
  refine norm_bound_of_energy (rate := rate) hy (fun u hu ↦ ?_) ht
  let v := WithLp.ofLp (y u)
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hV.ne'
  have hsum : (∑ i, x u i) = vertexAverage (x 0) * (Fintype.card V : ℝ) :=
    (div_eq_iff hn).mp (hx.vertexAverage_eq_initial hu)
  have hv : v ⬝ᵥ (1 : V → ℝ) = 0 := by
    change (∑ i : V, (x u i - vertexAverage (x 0)) * (1 : ℝ)) = 0
    simp only [mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hsum]
    ring
  have hnorm : ‖y u‖ ^ 2 = v ⬝ᵥ v := by
    rw [← real_inner_self_eq_norm_sq]
    simpa [v] using (EuclideanSpace.inner_toLp_toLp v v)
  have hinner : ⟪y u, T (y u)⟫_ℝ = v ⬝ᵥ (L *ᵥ v) := by
    have hTy : T (y u) = WithLp.toLp 2 (L *ᵥ v) := by
      simpa [T, v] using (Matrix.toLpLin_toLp (p := 2) (q := 2) L v)
    rw [hTy]
    simpa [v, dotProduct_comm] using (EuclideanSpace.inner_toLp_toLp v (L *ᵥ v))
  rw [inner_neg_right, hinner, hnorm, neg_mul]
  exact neg_le_neg (algebraicConnectivity_mul_le end₁ end₂ hw hv)

/-- **Convergence to average consensus.** With positive weights on a connected, loopless
finite multigraph of at least two vertices, any solution of the Laplacian flow on the
closed half-line tends to the constant vector at its initial average. -/
theorem IsLaplacianFlow.tendsto_averageConsensusVector {end₁ end₂ : E → V} {w : E → ℝ}
    {x : ℝ → EuclideanSpace ℝ V} (hx : IsLaplacianFlow end₁ end₂ w x)
    (hw : ∀ e, 0 < w e) (hloop : ∀ e, end₁ e ≠ end₂ e) (hV : 2 ≤ Fintype.card V)
    (hconn : (underlyingGraph end₁ end₂).Connected) :
    Tendsto x atTop (𝓝 (averageConsensusVector (x 0))) := by
  let rate := algebraicConnectivity end₁ end₂ w
  have hpos : 0 < rate := (algebraicConnectivity_pos_iff end₁ end₂ hw hloop hV).2 hconn
  have hlarge : Tendsto (fun t : ℝ ↦ rate * t) atTop atTop := tendsto_id.const_mul_atTop hpos
  have hdecay : Tendsto (fun t : ℝ ↦
      Real.exp (-rate * t) * ‖x 0 - averageConsensusVector (x 0)‖) atTop (𝓝 0) := by
    simpa [Function.comp_def, neg_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlarge).mul_const
        ‖x 0 - averageConsensusVector (x 0)‖
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨b, hb⟩ := Metric.tendsto_atTop.1 hdecay ε hε
  refine ⟨max 0 b, fun t ht ↦ ?_⟩
  have h0 : 0 ≤ t := (le_max_left 0 b).trans ht
  have hsmall := hb t ((le_max_right 0 b).trans ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))] at hsmall
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (hx.norm_sub_averageConsensusVector_le (fun e ↦ (hw e).le)
    (by omega) h0) hsmall

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem continuous_componentAverage (end₁ end₂ : E → V) (a : V) :
    Continuous (componentAverage end₁ end₂ a) := by
  classical
  let C := Finset.univ.filter fun i ↦ (underlyingGraph end₁ end₂).Reachable a i
  change Continuous (fun x : EuclideanSpace ℝ V ↦ (∑ i ∈ C, x i) / (C.card : ℝ))
  fun_prop

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem componentAverage_constant (end₁ end₂ : E → V) (a : V) (r : ℝ) :
    componentAverage end₁ end₂ a (WithLp.toLp 2 (fun _ ↦ r)) = r := by
  classical
  let C := Finset.univ.filter fun i ↦ (underlyingGraph end₁ end₂).Reachable a i
  have ha : a ∈ C := by simp [C]
  have hC : (C.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨a, ha⟩).ne'
  change (∑ _i ∈ C, r) / (C.card : ℝ) = r
  apply (div_eq_iff hC).2
  simp [mul_comm]

/-- **Distinct component averages obstruct consensus.** If two initial component averages
are different, a weighted Laplacian trajectory on the closed half-line cannot tend to a
constant vector. This uses positive weights and no loops, not global connectivity. -/
theorem IsLaplacianFlow.not_tendsto_const_of_componentAverage_ne
    {end₁ end₂ : E → V} {w : E → ℝ} {x : ℝ → EuclideanSpace ℝ V}
    (hx : IsLaplacianFlow end₁ end₂ w x) (hw : ∀ e, 0 < w e)
    (hloop : ∀ e, end₁ e ≠ end₂ e) {a b : V}
    (hab : componentAverage end₁ end₂ a (x 0) ≠ componentAverage end₁ end₂ b (x 0))
    (r : ℝ) : ¬ Tendsto x atTop (𝓝 (WithLp.toLp 2 (fun _ ↦ r))) := by
  intro h
  have havg (v : V) : componentAverage end₁ end₂ v (x 0) = r := by
    have hv := (continuous_componentAverage end₁ end₂ v).continuousAt.tendsto.comp h
    rw [componentAverage_constant] at hv
    have heq : (fun t ↦ componentAverage end₁ end₂ v (x t)) =ᶠ[atTop]
        (fun _ ↦ componentAverage end₁ end₂ v (x 0)) :=
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hx.componentAverage_eq_initial hw hloop v ht
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' heq.symm) hv
  exact hab ((havg a).trans (havg b).symm)

/-- **Matrix-exponential Laplacian trajectory.** Start from `x₀` and apply the matrix
exponential `exp (-tL)` at time `t`, in Euclidean coordinates. -/
noncomputable def laplacianTrajectory (end₁ end₂ : E → V) (w : E → ℝ)
    (x₀ : EuclideanSpace ℝ V) (t : ℝ) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (NormedSpace.exp ((-t) • laplacian end₁ end₂ w) *ᵥ WithLp.ofLp x₀)

/-- At time zero the matrix-exponential trajectory equals its chosen initial state. -/
@[simp]
theorem laplacianTrajectory_zero (end₁ end₂ : E → V) (w : E → ℝ)
    (x₀ : EuclideanSpace ℝ V) : laplacianTrajectory end₁ end₂ w x₀ 0 = x₀ := by
  simp [laplacianTrajectory]

open scoped Matrix.Norms.Operator in
/-- **Existence of weighted Laplacian flow.** The matrix exponential of `-tL`, applied to
any initial vector, solves `x' = -Lx` on the closed half-line. -/
theorem isLaplacianFlow_laplacianTrajectory (end₁ end₂ : E → V) (w : E → ℝ)
    (x₀ : EuclideanSpace ℝ V) : IsLaplacianFlow end₁ end₂ w
      (laplacianTrajectory end₁ end₂ w x₀) := by
  let φ := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := V)).toAlgEquiv
  let L := laplacian end₁ end₂ w
  let T := φ L
  let := NormedAlgebra.restrictScalars ℚ ℝ (EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V)
  have hφ : Continuous φ := φ.toLinearMap.continuous_of_finiteDimensional
  have hp : laplacianTrajectory end₁ end₂ w x₀ =
      fun t ↦ NormedSpace.exp (t • (-T)) x₀ := by
    funext t
    change φ (NormedSpace.exp ((-t) • L)) x₀ = NormedSpace.exp (t • (-T)) x₀
    have hsmul : φ ((-t) • L) = t • (-T) := by
      simp [T, neg_smul, smul_neg]
    have he := NormedSpace.map_exp φ hφ ((-t) • L)
    rw [hsmul] at he
    exact congrArg (fun f : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V ↦ f x₀) he
  intro t _
  rw [hp]
  change HasDerivWithinAt (fun u ↦ NormedSpace.exp (u • (-T)) x₀)
    (-(T (NormedSpace.exp (t • (-T)) x₀))) (Ici 0) t
  have hd := (hasDerivAt_exp_smul_const' (-T) t).clm_apply (hasDerivAt_const t x₀)
  simpa [mul_apply_eq_comp] using hd.hasDerivWithinAt

/-- **Matrix form of average consensus.** For positive weights on a connected, loopless
finite multigraph of at least two vertices, the matrix exponential `exp (-tL)` tends
entrywise to the matrix with every entry `1 / |V|` as `t → ∞`. -/
theorem tendsto_exp_neg_laplacian {end₁ end₂ : E → V} {w : E → ℝ}
    (hw : ∀ e, 0 < w e) (hloop : ∀ e, end₁ e ≠ end₂ e) (hV : 2 ≤ Fintype.card V)
    (hconn : (underlyingGraph end₁ end₂).Connected) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp ((-t) • laplacian end₁ end₂ w)) atTop
      (𝓝 (Matrix.of (fun _ _ : V ↦ (Fintype.card V : ℝ)⁻¹))) := by
  change Tendsto (fun (t : ℝ) (i j : V) ↦
    (NormedSpace.exp ((-t) • laplacian end₁ end₂ w)) i j) atTop
    (𝓝 (fun _ _ : V ↦ (Fintype.card V : ℝ)⁻¹))
  refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
  let e : EuclideanSpace ℝ V := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  let trajectory := laplacianTrajectory end₁ end₂ w e
  have hf : IsLaplacianFlow end₁ end₂ w trajectory := isLaplacianFlow_laplacianTrajectory _ _ _ _
  have h0 : trajectory 0 = e := laplacianTrajectory_zero _ _ _ _
  have h := hf.tendsto_averageConsensusVector hw hloop hV hconn
  rw [h0] at h
  have hi := (PiLp.continuous_apply 2 (fun _ : V ↦ ℝ) i).continuousAt.tendsto.comp h
  have havg : vertexAverage e = (Fintype.card V : ℝ)⁻¹ := by
    simp [e, vertexAverage, Pi.single_apply, one_div]
  have hentry (t : ℝ) : trajectory t i = NormedSpace.exp ((-t) • laplacian end₁ end₂ w) i j := by
    simp [trajectory, laplacianTrajectory, e]
  simpa [Function.comp_def, averageConsensusVector, havg, hentry] using hi

end EndpointMapMultigraph
