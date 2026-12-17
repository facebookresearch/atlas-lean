/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Moments.CovarianceMatrix
public import Mathlib.LinearAlgebra.Matrix.Trace
import CSLibExt.MachineLearning.Regression.LeastSquares
import Mathlib.Tactic.Ring

/-!
# Myopic control of neural dynamics

The control matches the controlled and target *increments at the same state*, not the distance
from an independently evolving target trajectory. Common additive process noise cancels in this
comparison. For linear increments the posterior covariance contributes an additive constant to
the cost; the remaining optimization is a one-stage quadratic control problem at the state mean.
When the control Jacobian varies with the state, the optimizer instead uses the expected Gram
matrix and the cross moment between the Jacobian and the uncontrolled mismatch.
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.MyopicLinearSeparation

open MeasureTheory ProbabilityTheory Matrix Cslib.MachineLearning.LeastSquares

/-- **One-step dynamics cost.** For a posterior law `P`, controlled and target increments `F ω u`
and `G ω` in `ℝⁿ` evaluated at the same state, control `u ∈ ℝᵐ` and penalty weight `γ`, the cost
is `E[∑ᵢ (Fᵢ − Gᵢ)²] + γ uᵀu`. A myopic control minimizes this over `u`. The expression uses the
real Bochner integral (zero for a nonintegrable integrand); the model uses a probability measure,
an integrable squared mismatch and `γ > 0`.

Sources: D. Hocker and I. M. Park, *Myopic control of neural dynamics*, PLoS Computational Biology
15(3) (2019), e1006854, Eq. (5). https://doi.org/10.1371/journal.pcbi.1006854 -/
noncomputable def cost {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ} (P : Measure Ω)
    (F : Ω → (Fin m → ℝ) → Fin n → ℝ) (G : Ω → Fin n → ℝ) (γ : ℝ) (u : Fin m → ℝ) : ℝ :=
  (∫ ω, ∑ i, (F ω u i - G ω i) ^ 2 ∂P) + γ * (u ⬝ᵥ u)

/-- **Linear myopic feedback.** For real state matrices `A,T` of size `n × n`, an `n × m`
control matrix `B`, state mean `μ` and penalty `γ`, the feedback is
`−(BᵀB + γI)⁻¹ Bᵀ(A − T)μ`. The matrix inverse is zero on singular matrices; `γ > 0` makes
the regularized Gram matrix invertible. The coefficient here is obtained by minimizing Eq. (5).

Sources: D. Hocker and I. M. Park, *Myopic control of neural dynamics*, PLoS Computational Biology
15(3) (2019), e1006854, Theorem 1, Eqs. (5)–(9); normalization derived here from Eq. (5).
https://doi.org/10.1371/journal.pcbi.1006854 -/
noncomputable def linearFeedback {n m : ℕ} (A T : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ) (μ : Fin n → ℝ) : Fin m → ℝ :=
  -((γ • 1 + Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ ((A - T) *ᵥ μ)))

/-- **Feedback for the null-control linearization.** Given the null-control and target increments
`f ω,G ω ∈ ℝⁿ` and the `n × m` control Jacobian `B ω` at null control, use `f ω + B ω u` as
the first-order model. Its feedback formula is `−(E[BᵀB] + γI)⁻¹ E[Bᵀ(f − G)]`, with entrywise
expectations under the state belief `P`. This defines the formula, not an exact optimum for the
original nonlinear dynamics. The model uses integrable entries, a probability law and `γ > 0`;
the integral and matrix inverse are totalized by zero outside their respective domains.

Sources: D. Hocker and I. M. Park, *Myopic control of neural dynamics*, PLoS Computational Biology
15(3) (2019), e1006854, Eqs. (10)–(12). https://doi.org/10.1371/journal.pcbi.1006854 -/
noncomputable def linearizedFeedback {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ} (P : Measure Ω)
    (f G : Ω → Fin n → ℝ) (B : Ω → Matrix (Fin n) (Fin m) ℝ) (γ : ℝ) : Fin m → ℝ :=
  let gram := Matrix.of fun i j ↦ ∫ ω, ((B ω)ᵀ * B ω) i j ∂P
  let cross := fun i ↦ ∫ ω, ((B ω)ᵀ *ᵥ (f ω - G ω)) i ∂P
  Neg.neg ((γ • 1 + gram)⁻¹ *ᵥ cross)

private theorem mean_row {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ} {P : Measure Ω}
    {X : Ω → Fin n → ℝ} (D : Matrix (Fin k) (Fin n) ℝ)
    (hX : ∀ j, Integrable (fun ω ↦ X ω j) P) (i : Fin k) :
    (∫ ω, (D *ᵥ X ω) i ∂P) = (D *ᵥ CDIS.meanVector (fun j ω ↦ X ω j) P) i := by
  change (∫ ω, ∑ j, D i j * X ω j ∂P) = ∑ j, D i j * ∫ ω, X ω j ∂P
  rw [integral_finsetSum _ fun j _ ↦ (hX j).const_mul (D i j)]
  simp only [integral_const_mul]

/-- **Linear cost decomposition.** Let $P$ be a probability measure on $\Omega$ and let
$X : \Omega \to \mathbb{R}^n$ be a random state each of whose coordinates lies in $L^2(P)$. Let
$A$ and $T$ be real $n \times n$ matrices, $B$ a real $n \times m$ matrix, $\gamma$ any real
number and $u \in \mathbb{R}^m$. Write $D = A - T$, $\mu = \mathbb{E}[X]$ and $\Sigma$ for the
covariance matrix of $X$, and $\lVert \cdot \rVert$ for the Euclidean norm. The one-step cost
$\mathbb{E}\lVert AX + Bu - TX \rVert^2 + \gamma \lVert u \rVert^2$ of the controlled increment
$AX + Bu$ against the target increment $TX$ equals

$$\operatorname{tr}(D^\top D \Sigma) + \lVert D\mu + Bu \rVert^2 + \gamma \lVert u \rVert^2.$$

The squared mean mismatch $\lVert D\mu + Bu \rVert^2$ is part of the cost even when $\Sigma = 0$.

Sources: D. Hocker and I. M. Park, *Myopic control of neural dynamics*, PLoS Computational Biology
15(3) (2019), e1006854, Eqs. (5)–(8); the full constant term is derived here from Eq. (5).
https://doi.org/10.1371/journal.pcbi.1006854 -/
theorem linear_cost_eq {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Fin n → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (A T : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ) (u : Fin m → ℝ) :
    let D := A - T
    let μ := CDIS.meanVector (fun i ω ↦ X ω i) P
    let S := CDIS.covMatrix (fun i ω ↦ X ω i) P
    let e := D *ᵥ μ + B *ᵥ u
    cost P (fun ω v ↦ A *ᵥ X ω + B *ᵥ v) (fun ω ↦ T *ᵥ X ω) γ u =
      (Dᵀ * D * S).trace + (e ⬝ᵥ e) + γ * (u ⬝ᵥ u) := by
  intro D μ S e
  let Y (i : Fin n) (ω : Ω) := (D *ᵥ X ω) i
  let b := B *ᵥ u
  have hY (i) : MemLp (Y i) 2 P := by
    change MemLp (fun ω ↦ ∑ j, D i j * X ω j) 2 P
    exact memLp_finsetSum Finset.univ fun j _ ↦ (hX j).const_mul (D i j)
  have hZ (i) : MemLp (fun ω ↦ Y i ω + b i) 2 P := (hY i).add (memLp_const _)
  have hrow (i) : (∫ ω, (Y i ω + b i) ^ 2 ∂P) = D i ⬝ᵥ (S *ᵥ D i) + e i ^ 2 := by
    have h := variance_eq_sub (hZ i)
    change variance (fun ω ↦ Y i ω + b i) P = (∫ ω, (Y i ω + b i) ^ 2 ∂P) -
      (∫ ω, Y i ω + b i ∂P) ^ 2 at h
    rw [variance_add_const (hY i).aestronglyMeasurable,
      integral_add ((hY i).integrable one_le_two) (integrable_const _)] at h
    have hmean : (∫ ω, Y i ω ∂P) = (D *ᵥ μ) i :=
      mean_row D (fun j ↦ (hX j).integrable one_le_two) i
    have hvar : D i ⬝ᵥ (S *ᵥ D i) = variance (Y i) P := CDIS.dotProduct_covMatrix_mulVec hX _
    rw [hmean] at h
    rw [hvar]
    simpa [e, b] using (sub_eq_iff_eq_add.mp h.symm)
  have htrace : (Dᵀ * D * S).trace = ∑ i, D i ⬝ᵥ (S *ᵥ D i) := by
    rw [← trace_mul_cycle D S Dᵀ, Matrix.mul_assoc]
    rfl
  have hdiff (ω : Ω) (i : Fin n) : (A *ᵥ X ω + B *ᵥ u) i - (T *ᵥ X ω) i = Y i ω + b i := by
    simp only [Y, D, b, sub_mulVec, Pi.sub_apply, Pi.add_apply]
    ring
  unfold cost
  simp_rw [hdiff]
  rw [integral_finsetSum _ fun i _ ↦ (hZ i).integrable_sq]
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, htrace]
  simp only [sq, dotProduct]

/-- **Separation for linear myopic control.** Let $P$ be a probability measure on $\Omega$, let
$X : \Omega \to \mathbb{R}^n$ be a random state each of whose coordinates lies in $L^2(P)$, let
$A$ and $T$ be real $n \times n$ matrices, $B$ a real $n \times m$ matrix and $\gamma > 0$. For
$u \in \mathbb{R}^m$, consider the one-step cost
$J(u) = \mathbb{E}\lVert AX + Bu - TX \rVert^2 + \gamma \lVert u \rVert^2$ of the controlled
increment $AX + Bu$ against the target increment $TX$, with $\lVert \cdot \rVert$ the Euclidean
norm. A control $u$ minimizes $J$ over all of $\mathbb{R}^m$ if and only if

$$u = -(B^\top B + \gamma I_m)^{-1} B^\top (A - T)\, \mathbb{E}[X],$$

where $I_m$ is the $m \times m$ identity matrix. The minimizer exists, is unique, and depends on
the law of $X$ only through its mean $\mathbb{E}[X]$.

Sources: D. Hocker and I. M. Park, *Myopic control of neural dynamics*, PLoS Computational Biology
15(3) (2019), e1006854, Theorem 1 and Eqs. (5)–(9); the minimizing coefficient is derived here
from Eq. (5). https://doi.org/10.1371/journal.pcbi.1006854 -/
theorem isMinOn_linear_cost_iff {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Fin n → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (A T : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    (u : Fin m → ℝ) :
    IsMinOn (cost P (fun ω v ↦ A *ᵥ X ω + B *ᵥ v) (fun ω ↦ T *ᵥ X ω) γ) Set.univ u ↔
      u = linearFeedback A T B γ (CDIS.meanVector (fun i ω ↦ X ω i) P) := by
  let d := (A - T) *ᵥ CDIS.meanVector (fun i ω ↦ X ω i) P
  let J := cost P (fun ω v ↦ A *ᵥ X ω + B *ᵥ v) (fun ω ↦ T *ᵥ X ω) γ
  let c := ((A - T)ᵀ * (A - T) * CDIS.covMatrix (fun i ω ↦ X ω i) P).trace
  have hJ (v) : J v = c + ridge B (-d) γ v := by
    rw [show J v = _ from linear_cost_eq hX A T B γ v]
    change c + ((d + B *ᵥ v) ⬝ᵥ (d + B *ᵥ v)) + _ = _
    have he : -d - B *ᵥ v = -(d + B *ᵥ v) := by abel
    rw [ridge, rss, he, neg_dotProduct_neg, add_assoc]
  have hu : linearFeedback A T B γ (CDIS.meanVector (fun i ω ↦ X ω i) P) =
      ridgeEstimate B (-d) γ := by
    simp only [linearFeedback, ridgeEstimate, mulVec_neg, d, add_comm (γ • (1 : Matrix _ _ ℝ))]
  change IsMinOn J Set.univ u ↔ _
  rw [hu, isMinOn_univ_iff]
  simp_rw [hJ, add_le_add_iff_left]
  constructor
  · intro h
    exact eq_ridgeEstimate_of_ridge_le B (-d) hγ (h _)
  · rintro rfl v
    exact ridge_le_ridgeEstimate B (-d) hγ v

private theorem dot_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    (v : Fin m → ℝ) {z : Ω → Fin m → ℝ} (hz : ∀ i, Integrable (fun ω ↦ z ω i) P) :
    Integrable (fun ω ↦ v ⬝ᵥ z ω) P ∧
      (∫ ω, v ⬝ᵥ z ω ∂P) = v ⬝ᵥ (fun i ↦ ∫ ω, z ω i ∂P) := by
  constructor
  · exact integrable_finsetSum Finset.univ fun i _ ↦ (hz i).const_mul (v i)
  · unfold dotProduct
    rw [integral_finsetSum _ fun i _ ↦ (hz i).const_mul (v i)]
    simp only [integral_const_mul]

/-- **Optimality with a state-dependent control Jacobian.** Let $P$ be a measure on $\Omega$, let
$f, G : \Omega \to \mathbb{R}^n$ be the null-control and target increments, let
$B : \Omega \to \mathbb{R}^{n \times m}$ be a possibly state-dependent control Jacobian, and let
$\gamma > 0$. Assume every entry of $B$ and every coordinate of $f - G$ lies in $L^2(P)$. Write
$\mathbb{E}$ for integration against $P$ and $\lVert \cdot \rVert$ for the Euclidean norm. Then
$u \in \mathbb{R}^m$ minimizes $\mathbb{E}\lVert f + Bu - G \rVert^2 + \gamma \lVert u \rVert^2$
over all of $\mathbb{R}^m$ if and only if

$$u = -\left(\mathbb{E}[B^\top B] + \gamma I_m\right)^{-1} \mathbb{E}[B^\top (f - G)],$$

where the expectations are taken entrywise and $I_m$ is the $m \times m$ identity matrix. No
independence or invertibility assumption is made, and $P$ need not be a probability measure.
This is an exact minimum for the model affine in the control, not for the nonlinear dynamics
before linearization.

Sources: D. Hocker and I. M. Park, *Myopic control of neural dynamics*, PLoS Computational Biology
15(3) (2019), e1006854, Eqs. (5), (10)–(12); unique global optimality derived here.
https://doi.org/10.1371/journal.pcbi.1006854 -/
theorem isMinOn_linearized_cost_iff {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ} {P : Measure Ω}
    (f G : Ω → Fin n → ℝ) (B : Ω → Matrix (Fin n) (Fin m) ℝ)
    (hr : ∀ i, MemLp (fun ω ↦ f ω i - G ω i) 2 P) (hB : ∀ i j, MemLp (fun ω ↦ B ω i j) 2 P)
    {γ : ℝ} (hγ : 0 < γ) (u : Fin m → ℝ) :
    IsMinOn (cost P (fun ω v ↦ f ω + B ω *ᵥ v) G γ) Set.univ u ↔
      u = linearizedFeedback P f G B γ := by
  let r (ω : Ω) := f ω - G ω
  let C (ω : Ω) := (B ω)ᵀ * B ω
  let d (ω : Ω) := (B ω)ᵀ *ᵥ r ω
  let M := Matrix.of fun i j ↦ ∫ ω, C ω i j ∂P
  let g := fun i ↦ ∫ ω, d ω i ∂P
  let H := γ • (1 : Matrix (Fin m) (Fin m) ℝ) + M
  let k := H⁻¹ *ᵥ g
  let J := cost P (fun ω v ↦ f ω + B ω *ᵥ v) G γ
  have hC (i j) : Integrable (fun ω ↦ C ω i j) P :=
    integrable_finsetSum Finset.univ fun l _ ↦ (hB l i).integrable_mul (hB l j)
  have hd (i) : Integrable (fun ω ↦ d ω i) P :=
    integrable_finsetSum Finset.univ fun l _ ↦ (hB l i).integrable_mul (hr l)
  have hrr : Integrable (fun ω ↦ r ω ⬝ᵥ r ω) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hr i).integrable_mul (hr i)
  have hq (v : Fin m → ℝ) : Integrable (fun ω ↦ v ⬝ᵥ (C ω *ᵥ v)) P ∧
      (∫ ω, v ⬝ᵥ (C ω *ᵥ v) ∂P) = v ⬝ᵥ (M *ᵥ v) := by
    have hi (i) : Integrable (fun ω ↦ (C ω *ᵥ v) i) P :=
      integrable_finsetSum Finset.univ fun j _ ↦ (hC i j).mul_const (v j)
    refine ⟨(dot_moment v hi).1, (dot_moment v hi).2.trans ?_⟩
    congr 1
    funext i
    change (∫ ω, ∑ j, C ω i j * v j ∂P) = ∑ j, (∫ ω, C ω i j ∂P) * v j
    rw [integral_finsetSum _ fun j _ ↦ (hC i j).mul_const (v j)]
    simp only [integral_mul_const]
  have hpC (ω) : (C ω).PosSemidef := by
    simpa only [C, conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (B ω)
  have hpM : M.PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨isHermitian_iff_isSymm.mpr (IsSymm.ext ?_), ?_⟩
    · intro i j
      exact integral_congr_ae (.of_forall fun ω ↦ (hpC ω).isHermitian.isSymm.apply i j)
    · intro v
      rw [star_trivial, ← (hq v).2]
      exact integral_nonneg fun ω ↦ by simpa using (hpC ω).dotProduct_mulVec_nonneg v
  have hH : H.PosDef := (PosDef.one.smul hγ).add_posSemidef hpM
  have hnormal : H *ᵥ k = g := by
    change H *ᵥ (H⁻¹ *ᵥ g) = g
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det H).mp hH.isUnit), one_mulVec]
  have expand (v) : J v = (∫ ω, r ω ⬝ᵥ r ω ∂P) + 2 * (v ⬝ᵥ g) + v ⬝ᵥ (H *ᵥ v) := by
    have point (ω) : (∑ i, ((f ω + B ω *ᵥ v) i - G ω i) ^ 2) =
        r ω ⬝ᵥ r ω + 2 * (v ⬝ᵥ d ω) + v ⬝ᵥ (C ω *ᵥ v) := by
      have hc : v ⬝ᵥ d ω = (B ω *ᵥ v) ⬝ᵥ r ω := by
        change v ⬝ᵥ ((B ω)ᵀ *ᵥ r ω) = _
        rw [dotProduct_mulVec, vecMul_transpose]
      have hm : v ⬝ᵥ (C ω *ᵥ v) = (B ω *ᵥ v) ⬝ᵥ (B ω *ᵥ v) := by
        change v ⬝ᵥ (((B ω)ᵀ * B ω) *ᵥ v) = _
        rw [← mulVec_mulVec, dotProduct_mulVec v (B ω)ᵀ, vecMul_transpose]
      calc
        _ = (r ω + B ω *ᵥ v) ⬝ᵥ (r ω + B ω *ᵥ v) := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [r, Pi.add_apply, Pi.sub_apply]
          ring
        _ = _ := by
          rw [hc, hm]
          simp only [add_dotProduct, dotProduct_add, dotProduct_comm (r ω) (B ω *ᵥ v)]
          ring
    change (∫ ω, ∑ i, ((f ω + B ω *ᵥ v) i - G ω i) ^ 2 ∂P) + _ = _
    simp_rw [point]
    have hs : Integrable (fun ω ↦ r ω ⬝ᵥ r ω + 2 * (v ⬝ᵥ d ω)) P :=
      hrr.add ((dot_moment v hd).1.const_mul 2)
    rw [integral_add hs (hq v).1, integral_add hrr ((dot_moment v hd).1.const_mul 2),
      integral_const_mul, (dot_moment v hd).2, (hq v).2]
    simp only [H, g, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    ring
  have gap (v) : J v = J (-k) + (v + k) ⬝ᵥ (H *ᵥ (v + k)) := by
    rw [expand, expand, ← hnormal]
    simp only [mulVec_add, mulVec_neg, add_dotProduct, dotProduct_add, neg_dotProduct,
      dotProduct_neg, hH.isHermitian.isSymm.dotProduct_mulVec_comm (x := k) (y := v)]
    ring
  change IsMinOn J Set.univ u ↔ u = -k
  rw [isMinOn_univ_iff]
  constructor
  · intro h
    by_contra hne
    have hn : u + k ≠ 0 := fun hzero ↦ hne (eq_neg_of_add_eq_zero_left hzero)
    have hp : 0 < (u + k) ⬝ᵥ (H *ᵥ (u + k)) := by simpa using hH.dotProduct_mulVec_pos hn
    have hle := h (-k)
    rw [gap u] at hle
    exact (not_le_of_gt (lt_add_of_pos_right _ hp)) hle
  · rintro rfl v
    rw [gap v]
    exact le_add_of_nonneg_right (by simpa using hH.posSemidef.dotProduct_mulVec_nonneg (v + k))

/-- **Constant-Jacobian specialization.** Let $P$ be a probability measure on $\Omega$, let
$X : \Omega \to \mathbb{R}^n$ be a random state with integrable coordinates, let $A$ and $T$ be
real $n \times n$ matrices, $B$ a real $n \times m$ matrix and $\gamma$ any real number. Take
$f = AX$, $G = TX$ and the constant Jacobian $B$; write $\mathbb{E}$ for the expectation under
$P$, taken entrywise, and $I_m$ for the $m \times m$ identity matrix, and take the inverse of a
singular matrix to be zero. Then the null-control linearization formula
$-(\mathbb{E}[B^\top B] + \gamma I_m)^{-1}\, \mathbb{E}[B^\top (f - G)]$ equals the linear feedback
$-(B^\top B + \gamma I_m)^{-1} B^\top (A - T)\, \mathbb{E}[X]$. The identity does not require
$\gamma > 0$.

Sources: D. Hocker and I. M. Park, *Myopic control of neural dynamics*, PLoS Computational Biology
15(3) (2019), e1006854, Eqs. (5)–(12); specialization derived here.
https://doi.org/10.1371/journal.pcbi.1006854 -/
theorem linearizedFeedback_linear {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Fin n → ℝ} (hX : ∀ i, Integrable (fun ω ↦ X ω i) P)
    (A T : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ) :
    linearizedFeedback P (fun ω ↦ A *ᵥ X ω) (fun ω ↦ T *ᵥ X ω) (fun _ ↦ B) γ =
      linearFeedback A T B γ (CDIS.meanVector (fun i ω ↦ X ω i) P) := by
  have hg : (Matrix.of fun i j ↦ ∫ _ : Ω, (Bᵀ * B) i j ∂P) = Bᵀ * B := by ext; simp
  have hc : (fun i ↦ ∫ ω, (Bᵀ *ᵥ (A *ᵥ X ω - T *ᵥ X ω)) i ∂P) =
      Bᵀ *ᵥ ((A - T) *ᵥ CDIS.meanVector (fun i ω ↦ X ω i) P) := by
    funext i
    simp only [← sub_mulVec, mulVec_mulVec]
    exact mean_row _ hX i
  simp only [linearizedFeedback, linearFeedback, hg, hc]

end Domains.Biology.Neuroscience.MyopicLinearSeparation
