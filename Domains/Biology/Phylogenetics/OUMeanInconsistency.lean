/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# A variance floor for the mean of a stationary OU tree

The tree is used in two equivalent descriptions: the covariance between locations at distance `d`
is `γ exp (-α d)`, and a centered state is attenuated by `exp (-α l)` along an edge of length `l`,
with an independent innovation. For the sharp finite-tree bound, cut each of the `k` root branches
at the same distance `t` from the root. Projecting a weighted tip mean on the average of the cut
states accounts for the common root signal and the innovations before the cut. No constraint on the
signs of the tip weights is needed. In particular a misspecified working covariance is allowed.

The impossibility result concerns arbitrary estimators, not just linear estimators. It uses overlap
of Gaussian root laws, not the inference (false without further hypotheses) that a variance floor
alone rules out convergence in probability.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal ENNReal

namespace Phylogenetics.OrnsteinUhlenbeck

/-- The stationary OU covariance at sites with distance function `d` is `γ exp (-α dᵢⱼ)`.
For the probabilistic interpretation `α > 0` is the attraction rate and `γ = σ²/(2α)` is the
stationary root variance. The formula itself is defined for arbitrary real arguments.
Sources: Ho and Ané, *Asymptotic theory with hierarchical autocorrelation*, (1), arXiv:1306.1322. -/
def treeCov {ι : Type*} (α γ : ℝ) (d : ι → ι → ℝ) : Matrix ι ι ℝ :=
  of fun i j => γ * Real.exp (-α * d i j)

/-- For a finite tip set and working covariance `V`, the intercept-only GLS weights are
`V⁻¹ 1 / (1ᵀ V⁻¹ 1)`. The inverse and division are totalized; the statistical interpretation
requires a nonempty tip set and positive definite `V`.
Sources: Ho and Ané, proof of Theorem 2.2, arXiv:1306.1322. -/
def meanWeights {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℝ) : ι → ℝ :=
  ((1 : ι → ℝ) ⬝ᵥ (V⁻¹ *ᵥ 1))⁻¹ • (V⁻¹ *ᵥ 1)

private lemma information_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) : 0 < (1 : ι → ℝ) ⬝ᵥ (V⁻¹ *ᵥ 1) := by
  simpa using hV.inv.dotProduct_mulVec_pos (one_ne_zero : (1 : ι → ℝ) ≠ 0)

/-- For a finite nonempty set of tips and a positive definite working covariance `V`, the
intercept-only GLS weights sum to one, hence preserve every constant mean.
Sources: Ho and Ané, proof of Theorem 2.2, arXiv:1306.1322. -/
theorem sum_meanWeights {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) : ∑ i, meanWeights V i = 1 := by
  have he : (1 : ι → ℝ) ⬝ᵥ meanWeights V = 1 := by
    rw [meanWeights, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ (information_pos hV).ne']
  simpa [dotProduct] using he

private lemma gls_normal {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Matrix ι ι ℝ}
    (hV : V.PosDef) : V *ᵥ (V⁻¹ *ᵥ (1 : ι → ℝ)) = 1 := by
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hV.isUnit), one_mulVec]

/-- For a finite nonempty tip set, a positive definite true covariance `V`, and any weights `w`
whose sum is one, the true GLS variance is exactly `(1ᵀ V⁻¹ 1)⁻¹`, no larger than `wᵀ V w`.
The competitor includes the GLS weights of any positive definite working covariance.
Sources: Ho and Ané, proof of Theorem 2.2, arXiv:1306.1322 (Gauss–Markov comparison). -/
theorem meanWeights_optimal {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) (w : ι → ℝ) (hw : ∑ i, w i = 1) :
    meanWeights V ⬝ᵥ (V *ᵥ meanWeights V) = ((1 : ι → ℝ) ⬝ᵥ (V⁻¹ *ᵥ 1))⁻¹ ∧
      ((1 : ι → ℝ) ⬝ᵥ (V⁻¹ *ᵥ 1))⁻¹ ≤ w ⬝ᵥ (V *ᵥ w) := by
  have hn := gls_normal hV
  have hs := information_pos hV
  have hw' : w ⬝ᵥ 1 = 1 := by simpa [dotProduct] using hw
  constructor
  · conv_lhs => arg 2; rw [meanWeights, mulVec_smul, hn]
    rw [dotProduct_smul, smul_eq_mul, show meanWeights V ⬝ᵥ 1 = 1 by
      simpa [dotProduct] using sum_meanWeights hV, mul_one]
  · have h := hV.star_dotProduct_mulVec_mul_le w (V⁻¹ *ᵥ 1)
    simp only [star_trivial, hn, hw', one_mul] at h
    rw [dotProduct_comm (V⁻¹ *ᵥ 1) 1] at h
    simpa only [one_div] using (div_le_iff₀ hs).2 h

private lemma variance_weighted {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Y : ι → Ω → ℝ) (hY : ∀ i, MemLp (Y i) 2 P)
    (w : ι → ℝ) : Var[fun ω => ∑ i, w i * Y i ω; P] =
      w ⬝ᵥ ((of fun i j => cov[Y i, Y j; P]) *ᵥ w) := by
  rw [variance_fun_sum (fun i => (hY i).const_mul (w i))]
  simp only [covariance_const_mul_left, covariance_const_mul_right, dotProduct, mulVec,
    of_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- On a finite nonempty set of tips with true stationary OU covariance `γ exp (-α dᵢⱼ)`
positive definite, square-integrable tip values under a probability law, and a positive definite
working covariance `W`, the variance under the true law of the fitted GLS estimator is at least
`(1ᵀ V⁻¹ 1)⁻¹`, and equals that expression for the true fit `W = V`. Here `V` includes `γ`.
Sources: Ho and Ané, model (1) and the proof of Theorem 2.2, arXiv:1306.1322. -/
theorem gls_variance_comparison {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {α γ : ℝ} {d : ι → ι → ℝ}
    (Y : ι → Ω → ℝ) (hY : ∀ i, MemLp (Y i) 2 P)
    (hc : ∀ i j, cov[Y i, Y j; P] = treeCov α γ d i j)
    (hV : (treeCov α γ d).PosDef) {W : Matrix ι ι ℝ} (hW : W.PosDef) :
    Var[fun ω => ∑ i, meanWeights (treeCov α γ d) i * Y i ω; P] =
        ((1 : ι → ℝ) ⬝ᵥ ((treeCov α γ d)⁻¹ *ᵥ 1))⁻¹ ∧
      ((1 : ι → ℝ) ⬝ᵥ ((treeCov α γ d)⁻¹ *ᵥ 1))⁻¹ ≤
        Var[fun ω => ∑ i, meanWeights W i * Y i ω; P] := by
  have he : (of fun i j => cov[Y i, Y j; P]) = treeCov α γ d := Matrix.ext hc
  simpa only [variance_weighted Y hY, he] using
    meanWeights_optimal hV (meanWeights W) (sum_meanWeights hW)

private lemma sum_cut {κ : Type*} [Fintype κ] [DecidableEq κ] (a b : ℝ) (i : κ) :
    (∑ j : κ, (a + if i = j then b else 0)) = Fintype.card κ * a + b := by
  simp [Finset.sum_add_distrib]

private lemma cut_projection {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty κ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ι → Ω → ℝ) (C : κ → Ω → ℝ) (hY : ∀ i, MemLp (Y i) 2 P)
    (hC : ∀ j, MemLp (C j) 2 P) (branch : ι → κ) (w : ι → ℝ) (hw : ∑ i, w i = 1)
    {u a b : ℝ} (hCC : ∀ i j, cov[C i, C j; P] = a + if i = j then b else 0)
    (hYC : ∀ i j, cov[Y i, C j; P] = u * (a + if branch i = j then b else 0)) :
    u ^ 2 * (a + b / Fintype.card κ) ≤ Var[fun ω => ∑ i, w i * Y i ω; P] := by
  let k : ℝ := Fintype.card κ
  have hk : 0 < k := Nat.cast_pos.mpr Fintype.card_pos
  let S := fun ω => ∑ j, C j ω
  let U := fun ω => ∑ i, w i * Y i ω
  have hS : MemLp S 2 P := memLp_finsetSum _ fun j _ => hC j
  have hU : MemLp U 2 P := memLp_finsetSum _ fun i _ => (hY i).const_mul (w i)
  have hvar : Var[S; P] = k * (k * a + b) := by
    simp [S, variance_fun_sum hC, hCC, sum_cut, k, mul_add]
  have hrow (i : ι) : cov[Y i, S; P] = u * (k * a + b) := by
    rw [show S = (fun ω => ∑ j, C j ω) from rfl, covariance_fun_sum_right hC (hY i)]
    simp only [hYC, ← Finset.mul_sum, sum_cut, k]
  have hcov : cov[U, S; P] = u * (k * a + b) := by
    rw [show U = (fun ω => ∑ i, w i * Y i ω) from rfl,
      covariance_fun_sum_left (fun i => (hY i).const_mul (w i)) hS]
    simp only [covariance_const_mul_left, hrow, ← Finset.sum_mul, hw, one_mul]
  have h := variance_nonneg (U - (u / k) • S) P
  rw [variance_sub hU (hS.const_smul _), variance_smul, covariance_smul_right, hvar, hcov] at h
  change u ^ 2 * (a + b / k) ≤ Var[U; P]
  have he : 2 * (u / k * (u * (k * a + b))) - (u / k) ^ 2 * (k * (k * a + b)) =
      u ^ 2 * (a + b / k) := by field_simp; ring
  linarith

/-- On a finite ultrametric tree of height `T`, cut each of the finite nonempty set of root
branches at distance `t` from the root (in particular at the shortest root branch length).
In the distance table `d`, distinct cut points are `2t` apart and a tip is `T-t` from its own
cut point and `T+t` from every other one. Suppose all site values are square-integrable on a
probability space with stationary OU covariance `γ exp (-α d)`. For any signed tip weights of
sum one and `k` root branches, the variance is at least `γ exp (-2αT)(1 + (exp (2αt)-1)/k)`.
This moment inequality uses neither Gaussianity nor positivity of the weights.
Sources: Ho and Ané, Theorem 2.2, (7) and Lemma 2.3, arXiv:1306.1322. -/
theorem root_branch_variance_bound {ι κ V Ω : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty κ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α γ T t : ℝ} (d : V → V → ℝ) (tip : ι → V) (cut : κ → V) (branch : ι → κ)
    (hcc : ∀ i j, d (cut i) (cut j) = if i = j then 0 else 2 * t)
    (hyc : ∀ i j, d (tip i) (cut j) = if branch i = j then T - t else T + t)
    (X : V → Ω → ℝ) (hX : ∀ v, MemLp (X v) 2 P)
    (hc : ∀ v z, cov[X v, X z; P] = treeCov α γ d v z)
    (w : ι → ℝ) (hw : ∑ i, w i = 1) :
    γ * Real.exp (-2 * α * T) * (1 + (Real.exp (2 * α * t) - 1) / Fintype.card κ) ≤
      Var[fun ω => ∑ i, w i * X (tip i) ω; P] := by
  let a := γ * Real.exp (-2 * α * t)
  let u := Real.exp (-α * (T - t))
  have h := cut_projection (X ∘ tip) (X ∘ cut) (fun i => hX _) (fun j => hX _) branch w hw
    (u := u) (a := a) (b := γ - a) (by
      intro i j
      simp only [Function.comp_apply, hc, treeCov, of_apply, hcc]
      split_ifs
      · simp
      · rw [add_zero, show -α * (2 * t) = -2 * α * t by ring]) (by
      intro i j
      simp only [Function.comp_apply, hc, treeCov, of_apply, hyc]
      split_ifs
      · simp [u, mul_comm]
      · rw [add_zero, show -α * (T + t) = -α * (T - t) + (-2 * α * t) by ring, Real.exp_add]
        dsimp [u, a]; ring)
  have e₁ : u ^ 2 = Real.exp (-2 * α * T) * Real.exp (2 * α * t) := by
    dsimp [u]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have e₂ : Real.exp (2 * α * t) * Real.exp (-2 * α * t) = 1 := by
    rw [← Real.exp_add, show 2 * α * t + -2 * α * t = 0 by ring, Real.exp_zero]
  have he : u ^ 2 * (a + (γ - a) / Fintype.card κ) =
      γ * Real.exp (-2 * α * T) * (1 + (Real.exp (2 * α * t) - 1) / Fintype.card κ) := by
    rw [e₁, show a = γ * Real.exp (-2 * α * t) from rfl]
    calc
      _ = γ * Real.exp (-2 * α * T) * ((Real.exp (2 * α * t) * Real.exp (-2 * α * t)) +
          (Real.exp (2 * α * t) - Real.exp (2 * α * t) * Real.exp (-2 * α * t)) /
            Fintype.card κ) := by ring
      _ = _ := by rw [e₂]
  exact he ▸ h

/-- For any probability law of square-integrable tips and a stationary root of variance `γ > 0`,
if every tip has root covariance `γ exp (-αT)` (equal root-to-tip length `T`), `0 < α` and `T ≤ h`,
the GLS estimator based on any positive definite working covariance on the finite nonempty tips
has variance at least `γ exp (-2αh) > 0`. No accuracy of the working rate is required.
Sources: Ho and Ané, Theorem 2.2 and Appendix B.2, arXiv:1306.1322. -/
theorem bounded_height_gls {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α γ T h : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hT : T ≤ h)
    (Y : ι → Ω → ℝ) (R : Ω → ℝ) (hY : ∀ i, MemLp (Y i) 2 P) (hR : MemLp R 2 P)
    (hv : Var[R; P] = γ) (hc : ∀ i, cov[Y i, R; P] = γ * Real.exp (-α * T))
    {W : Matrix ι ι ℝ} (hW : W.PosDef) :
    0 < γ * Real.exp (-2 * α * h) ∧ γ * Real.exp (-2 * α * h) ≤
      Var[fun ω => ∑ i, meanWeights W i * Y i ω; P] := by
  let U := fun ω => ∑ i, meanWeights W i * Y i ω
  let c := Real.exp (-α * T)
  have hU : MemLp U 2 P := memLp_finsetSum _ fun i _ => (hY i).const_mul _
  have hcov : cov[U, R; P] = γ * c := by
    simp only [U, covariance_fun_sum_left (fun i => (hY i).const_mul (meanWeights W i)) hR,
      covariance_const_mul_left, hc, ← Finset.sum_mul, sum_meanWeights hW, one_mul, c]
  have hv' := variance_nonneg (U - c • R) P
  rw [variance_sub hU (hR.const_smul _), covariance_smul_right, variance_smul, hv, hcov] at hv'
  have hc' : c ^ 2 = Real.exp (-2 * α * T) := by
    dsimp [c]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hmono : -2 * α * h ≤ -2 * α * T := by nlinarith [mul_nonneg hα.le (sub_nonneg.mpr hT)]
  refine ⟨mul_pos hγ (Real.exp_pos _),
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmono) hγ.le).trans ?_⟩
  rw [← hc']; linarith only [hv']

private def starDist (i j : Fin 2) : ℝ := if i = j then 0 else 2

private lemma star_fit {β : ℝ} (hβ : 0 < β) :
    meanWeights (treeCov β 1 starDist) = fun _ => 1 / 2 := by
  let V := treeCov β 1 starDist
  let r := Real.exp (-β * 2)
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hV (i j : Fin 2) : V i j = if i = j then 1 else r := by
    simp [V, treeCov, starDist, r]; split_ifs <;> simp
  have hd : IsUnit V.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_fin_two]; simp [hV]
    nlinarith [mul_pos (sub_pos.mpr hr') (show 0 < 1 + r by linarith)]
  let v : Fin 2 → ℝ := fun _ => (1 + r)⁻¹
  have hv : V *ᵥ v = 1 := by
    ext i
    fin_cases i
    · simp [mulVec, dotProduct, hV, v, Fin.sum_univ_two]; field_simp
    · simp [mulVec, dotProduct, hV, v, Fin.sum_univ_two]; field_simp; ring
  have hi : V⁻¹ *ᵥ 1 = v := by
    rw [← hv, mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec]
  change meanWeights V = _
  rw [meanWeights, hi]
  ext i
  simp [dotProduct, v]
  field_simp

/-- On a two-tip star with both branches of length one, stationary variance one, and true
rate `(log 2)/2`, every positive fitted rate `β` gives the weights `(1/2,1/2)`. The variance
under the true covariance is `3/4`, exactly the right side of (7) with `k=2`, `T=t=1`.
In particular the wrong positive fitted rate `log 2` attains equality.
Sources: Ho and Ané, (1) and Theorem 2.2, (7), arXiv:1306.1322; counterexample derived here. -/
theorem two_tip_star_equality {β : ℝ} (hβ : 0 < β) :
    let d := fun (i j : Fin 2) => if i = j then (0 : ℝ) else 2
    let α := Real.log 2 / 2
    let w := meanWeights (treeCov β 1 d)
    w = (fun _ => 1 / 2) ∧ w ⬝ᵥ (treeCov α 1 d *ᵥ w) = 3 / 4 ∧
      Real.exp (-2 * α * 1) * (1 + (Real.exp (2 * α * 1) - 1) / 2) = 3 / 4 ∧
      0 < Real.log 2 ∧ Real.log 2 ≠ α := by
  dsimp only
  have hlog := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hmul : -(Real.log 2 / 2) * 2 = -Real.log 2 := by ring
  refine ⟨star_fit hβ, ?_, ?_, hlog, by linarith⟩
  · change meanWeights (treeCov β 1 starDist) ⬝ᵥ (treeCov (Real.log 2 / 2) 1 starDist *ᵥ
      meanWeights (treeCov β 1 starDist)) = 3 / 4
    rw [star_fit hβ]
    norm_num [dotProduct, mulVec, Fin.sum_univ_two, treeCov, starDist, hmul,
      Real.exp_neg, Real.exp_log]
  · rw [show -2 * (Real.log 2 / 2) * 1 = -Real.log 2 by ring,
      show 2 * (Real.log 2 / 2) * 1 = Real.log 2 by ring, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num

/-- With two unit branches, true attraction rate `(log 2)/2` and stationary variance one,
suppose the two tip variables are square-integrable under a probability law and have covariance
`exp (-α dᵢⱼ)` (distance zero on the diagonal and two off it). The actual variance of their GLS
estimate under any positive working rate is `3/4`, not just its value under the working model.
Sources: Ho and Ané, (1) and (7), arXiv:1306.1322; two-tip specialization derived here. -/
theorem variance_two_tip_star {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Y : Fin 2 → Ω → ℝ) (hY : ∀ i, MemLp (Y i) 2 P)
    (hc : ∀ i j, cov[Y i, Y j; P] = treeCov (Real.log 2 / 2) 1
      (fun i j : Fin 2 => if i = j then 0 else 2) i j) {β : ℝ} (hβ : 0 < β) :
    Var[fun ω => ∑ i, meanWeights (treeCov β 1 (fun i j : Fin 2 => if i = j then 0 else 2)) i *
      Y i ω; P] = 3 / 4 := by
  rw [variance_weighted Y hY]
  have he : (of fun i j => cov[Y i, Y j; P]) = treeCov (Real.log 2 / 2) 1 starDist := Matrix.ext hc
  rw [he]
  exact (two_tip_star_equality hβ).2.1

/-- Centered OU recursion down a root-to-tip path. Each edge `(l,e)` attenuates the entering
centered state `z` to `exp (-α l) z` and adds the innovation with label `e`. The empty path
returns `z`. In the stationary model the innovation on an edge of length `l ≥ 0` is centered
Gaussian of variance `γ(1-exp(-2αl))`; this deterministic recursion needs no assumptions.
Sources: Ho and Ané, Sections 1.2 and 2.2, arXiv:1306.1322. -/
def pathResponse {E : Type*} (α : ℝ) (noise : E → ℝ) : List (ℝ × E) → ℝ → ℝ
  | [], z => z
  | (l, e) :: es, z => pathResponse α noise es (Real.exp (-α * l) * z + noise e)

private lemma path_shift {E : Type*} (α : ℝ) (noise : E → ℝ) (p : List (ℝ × E)) (z v : ℝ) :
    pathResponse α noise p (z + v) = pathResponse α noise p z +
      Real.exp (-α * (p.map Prod.fst).sum) * v := by
  induction p generalizing z v with
  | nil => simp [pathResponse]
  | cons e p ih =>
    rcases e with ⟨l, e⟩
    simp only [pathResponse, List.map_cons, List.sum_cons]
    rw [show Real.exp (-α * l) * (z + v) + noise e =
      (Real.exp (-α * l) * z + noise e) + Real.exp (-α * l) * v by ring, ih,
      mul_add (-α), Real.exp_add]; ring

private lemma path_measurable {E A : Type*} [MeasurableSpace A] (α : ℝ) {z : A → ℝ}
    (hz : Measurable z) {noise : E → A → ℝ} (hn : ∀ e, Measurable (noise e))
    (p : List (ℝ × E)) : Measurable (fun x => pathResponse α (noise · x) p (z x)) := by
  induction p generalizing z with
  | nil => exact hz
  | cons e p ih => exact ih ((measurable_const.mul hz).add (hn e.2))

private lemma shifted_path {E : Type*} (α T μ z : ℝ) (noise : E → ℝ) (p : List (ℝ × E))
    (hp : (p.map Prod.fst).sum = T) :
    pathResponse α noise p (z + μ * Real.exp (α * T)) = μ + pathResponse α noise p z := by
  rw [path_shift, hp, neg_mul, Real.exp_neg]
  field_simp
  ring

/-- For a nested collection of tips in a single ultrametric tree of finite height `T`, represent
each tip by its finite edge path of total length `T`. Under the probability law `Q` the edge
innovations are measurable and independent of the centered stationary root `N(0,γ)`, `γ > 0`
(product law). A tip at mean `μ` is `μ` plus its centered path response. For any two means the
first law of the entire infinite tip sequence is absolutely continuous with respect to the second;
interchanging the means gives equivalence, not merely equivalence of the finite marginals.
No restrictions on the common innovation law beyond measurability are needed.
Sources: Ho and Ané, Theorem 2.1, arXiv:1306.1322; root-translation proof derived here. -/
theorem tip_law_absolutelyContinuous {E Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] {γ : ℝ≥0} (hγ : γ ≠ 0) (α T : ℝ)
    (p : ℕ → List (ℝ × E)) (hp : ∀ i, ((p i).map Prod.fst).sum = T)
    (noise : E → Ω → ℝ) (hn : ∀ e, Measurable (noise e)) (μ ν : ℝ) :
    let P := (gaussianReal 0 γ).prod Q
    let Y := fun m (x : ℝ × Ω) i => m + pathResponse α (noise · x.2) (p i) x.1
    P.map (Y μ) ≪ P.map (Y ν) := by
  let F := fun (x : ℝ × Ω) i => pathResponse α (noise · x.2) (p i) x.1
  have hF : Measurable F := Measurable.of_eval fun i =>
    path_measurable α measurable_fst (fun e => (hn e).comp measurable_snd) (p i)
  have hm (m : ℝ) : (((gaussianReal (m * Real.exp (α * T)) γ).prod Q).map F) =
      ((gaussianReal 0 γ).prod Q).map (fun (x : ℝ × Ω) i => m + F x i) := by
    let b := m * Real.exp (α * T)
    have he : (gaussianReal b γ).prod Q =
        ((gaussianReal 0 γ).prod Q).map (Prod.map (· + b) id) := by
      simpa [gaussianReal_map_add_const] using
        (Measure.map_prod_map (gaussianReal 0 γ) Q (measurable_id.add_const b) measurable_id)
    change (((gaussianReal b γ).prod Q).map F) = _
    rw [he, Measure.map_map hF (by fun_prop)]
    congr 1; ext x i
    exact shifted_path α T m x.1 (noise · x.2) (p i) (hp i)
  change _ ≪ _
  rw [← hm μ, ← hm ν]
  exact ((gaussianReal_absolutelyContinuous _ hγ).trans
    (gaussianReal_absolutelyContinuous' _ hγ) |>.prod (Measure.AbsolutelyContinuous.rfl)).map hF

private lemma common_root_part {γ : ℝ≥0} (hg : γ ≠ 0) {m M : ℝ} (hm : 0 ≤ m) (hM : m ≤ M) :
    (gaussianReal M γ).restrict (Set.Iic 0) ≤ gaussianReal m γ := by
  rw [gaussianReal_of_var_ne_zero _ hg, gaussianReal_of_var_ne_zero _ hg,
    restrict_withDensity measurableSet_Iic, ← withDensity_indicator measurableSet_Iic]
  apply withDensity_mono
  refine ae_of_all _ fun x => ?_
  by_cases hx : x ≤ 0
  · rw [Set.indicator_of_mem hx]
    apply ENNReal.ofReal_le_ofReal
    unfold gaussianPDFReal
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr hM) (show 0 ≤ M + m - 2 * x by linarith)]
  · rw [Set.indicator_of_notMem hx]; exact bot_le

/-- No sequence of estimators is consistent at both means 0 and 1 on bounded-height OU trees.
At stage `n` the finitely many tips have paths of the same total length `T n ≤ h`; their centered
states are the OU edge recursion from a nondegenerate stationary root `N(0,γ)`, independent of
the measurable edge innovations under the probability law `Q`. The attraction rate is positive.
For *any* measurable estimate from each tip vector, convergence in probability to the true mean
cannot hold at both parameter values. Neither nesting nor Gaussian branch noise is needed for
this implication: only the root law is used. In particular it applies to nested ultrametric trees
with Gaussian OU innovations, even when the successive rooted tree heights vary.
Sources: Ho and Ané, Theorem 2.1 and its consistency consequence, arXiv:1306.1322. -/
theorem not_consistent_on_bounded_trees {E Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] {γ : ℝ≥0} (hγ : γ ≠ 0) {α : ℝ} (hα : 0 < α)
    {T : ℕ → ℝ} {h : ℝ} (hT : ∀ n, T n ≤ h) (N : ℕ → ℕ)
    (p : (n : ℕ) → Fin (N n) → List (ℝ × E)) (hp : ∀ n i, ((p n i).map Prod.fst).sum = T n)
    (noise : E → Ω → ℝ) (hn : ∀ e, Measurable (noise e))
    (est : (n : ℕ) → (Fin (N n) → ℝ) → ℝ) (hest : ∀ n, Measurable (est n)) :
    let P := (gaussianReal 0 γ).prod Q
    let U := fun m n (x : ℝ × Ω) => est n (fun i => m + pathResponse α (noise · x.2) (p n i) x.1)
    ¬ (TendstoInMeasure P (U 0) atTop (fun _ => 0) ∧
      TendstoInMeasure P (U 1) atTop (fun _ => 1)) := by
  let M := Real.exp (α * h)
  let L := (gaussianReal M γ).restrict (Set.Iic 0)
  let P := (gaussianReal 0 γ).prod Q
  let U := fun m n (x : ℝ × Ω) => est n (fun i => m + pathResponse α (noise · x.2) (p n i) x.1)
  change ¬ (TendstoInMeasure P (U 0) atTop _ ∧ TendstoInMeasure P (U 1) atTop _)
  rintro ⟨h₀, h₁⟩
  have hlo : L ≤ gaussianReal 0 γ := common_root_part hγ le_rfl (Real.exp_pos _).le
  have hL : L Set.univ ≠ 0 := by
    change ((gaussianReal M γ).restrict (Set.Iic 0)) Set.univ ≠ 0
    rw [Measure.restrict_apply_univ]
    intro hz
    have hvol := gaussianReal_absolutelyContinuous' M hγ hz
    simp at hvol
  have : NeZero (L.prod Q) := ⟨by
    intro hz
    apply hL
    have he := congrArg (fun (m : Measure (ℝ × Ω)) => m (Set.univ ×ˢ Set.univ)) hz
    change L.prod Q (Set.univ ×ˢ Set.univ) = 0 at he
    rwa [Measure.prod_prod, show Q Set.univ = 1 from measure_univ, mul_one] at he⟩
  have h₀' : TendstoInMeasure (L.prod Q) (U 0) atTop (fun _ => 0) := fun ε hε =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h₀ ε hε)
      (fun _ => bot_le) (fun _ => Measure.prod_mono hlo le_rfl _)
  have hU (n : ℕ) : Measurable (U 0 n) := (hest n).comp (Measurable.of_eval fun i =>
    measurable_const.add (path_measurable α measurable_fst (fun e => (hn e).comp measurable_snd) _))
  have h₁' : TendstoInMeasure (L.prod Q) (U 0) atTop (fun _ => 1) := by
    rw [tendstoInMeasure_iff_dist] at h₁ ⊢
    intro ε hε
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h₁ ε hε) (fun _ => bot_le)
    intro n
    let b := Real.exp (α * T n)
    have hb : b ≤ M := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hT n) hα.le)
    let S := {x | ε ≤ dist (U 0 n x) 1}
    have hS : MeasurableSet S := measurableSet_le measurable_const ((hU n).dist measurable_const)
    calc
      (L.prod Q) S ≤ ((gaussianReal b γ).prod Q) S :=
        Measure.prod_mono (common_root_part hγ (Real.exp_pos _).le hb) le_rfl _
      _ = P ((Prod.map (· + b) id) ⁻¹' S) := by
        have he : (gaussianReal b γ).prod Q = P.map (Prod.map (· + b) id) := by
          simpa [P, gaussianReal_map_add_const] using
            (Measure.map_prod_map (gaussianReal 0 γ) Q (measurable_id.add_const b) measurable_id)
        rw [he]; exact Measure.map_apply (by fun_prop) hS
      _ = _ := by
        congr 1; ext x
        change (ε ≤ dist (est n _) 1) ↔ ε ≤ dist (est n _) 1
        have he (i : Fin (N n)) : pathResponse α (noise · x.2) (p n i) (x.1 + b) =
            1 + pathResponse α (noise · x.2) (p n i) x.1 := by
          simpa [b] using shifted_path α (T n) 1 x.1 (noise · x.2) (p n i) (hp n i)
        simp only [Prod.map, id_eq, zero_add, he]
  obtain ⟨x, hx⟩ := (tendstoInMeasure_ae_unique h₀' h₁').exists
  exact zero_ne_one hx

/-- At each stage let the finite nonempty tips have edge paths of equal length `T n ≤ h`,
positive attraction rate `α`, a nondegenerate Gaussian centered root of variance `γ`, and
measurable innovations under a common probability law independent of the root. For any sequence
of positive definite working covariances, the GLS tip means fail to converge in probability to
*any* fixed true mean `μ`. The proof uses that their estimation error is invariant under a shift
of the mean, unlike that of an arbitrary estimator.
Sources: Ho and Ané, Theorem 2.2, consistency conclusion, arXiv:1306.1322. -/
theorem gls_not_consistent {E Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] {γ : ℝ≥0} (hγ : γ ≠ 0) {α : ℝ} (hα : 0 < α)
    {T : ℕ → ℝ} {h : ℝ} (hT : ∀ n, T n ≤ h) (N : ℕ → ℕ) [∀ n, Nonempty (Fin (N n))]
    (p : (n : ℕ) → Fin (N n) → List (ℝ × E)) (hp : ∀ n i, ((p n i).map Prod.fst).sum = T n)
    (noise : E → Ω → ℝ) (hn : ∀ e, Measurable (noise e))
    (W : (n : ℕ) → Matrix (Fin (N n)) (Fin (N n)) ℝ) (hW : ∀ n, (W n).PosDef) (μ : ℝ) :
    ¬ TendstoInMeasure ((gaussianReal 0 γ).prod Q)
      (fun n (x : ℝ × Ω) => ∑ i, meanWeights (W n) i *
        (μ + pathResponse α (noise · x.2) (p n i) x.1)) atTop (fun _ => μ) := by
  let P := (gaussianReal 0 γ).prod Q
  let F (n : ℕ) (y : Fin (N n) → ℝ) := ∑ i, meanWeights (W n) i * y i
  let B (n : ℕ) (x : ℝ × Ω) := F n (fun i => pathResponse α (noise · x.2) (p n i) x.1)
  let U (m : ℝ) (n : ℕ) (x : ℝ × Ω) :=
    F n (fun i => m + pathResponse α (noise · x.2) (p n i) x.1)
  have hdist (m n x) : dist (U m n x) m = dist (B n x) 0 := by
    have hs : U m n x = m + B n x := by
      simp only [U, F, B, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        sum_meanWeights (hW n), one_mul]
    rw [hs]; simp
  have equiv (m : ℝ) : TendstoInMeasure P (U m) atTop (fun _ => m) ↔
      TendstoInMeasure P B atTop (fun _ => 0) := by simp only [tendstoInMeasure_iff_dist, hdist]
  intro hcon
  have hB := (equiv μ).mp hcon
  exact not_consistent_on_bounded_trees Q hγ hα hT N p hp noise hn F
    (by intro n; dsimp [F]; fun_prop) ⟨(equiv 0).mpr hB, (equiv 1).mpr hB⟩

end Phylogenetics.OrnsteinUhlenbeck
