/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Sequence.KalmanFilter
public import MathlibExt.Probability.Distributions.GaussianWhitening
public import Mathlib.Probability.HasLaw

/-! # The product law of normalized Kalman innovations

At each update, the current error and fresh noise split into an independent standard innovation
and posterior error. The other noises are untouched. Iterating this change of variables keeps
the *joint* law, rather than just the law of each innovation separately.
-/

public section

namespace Cslib.MachineLearning.Sequence.KalmanFilter

open MeasureTheory ProbabilityTheory Matrix MetaMathlibExt
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

private abbrev Vec (ι : Type*) := EuclideanSpace ℝ ι

omit [DecidableEq n] [Fintype p] [DecidableEq p] in
private theorem innovation_posDef {P : Matrix n n ℝ} {R : Matrix p p ℝ}
    (hP : P.PosSemidef) (hR : R.PosDef) (H : Matrix p n ℝ) : (H * P * Hᵀ + R).PosDef := by
  apply Matrix.PosDef.posSemidef_add _ hR
  simpa only [conjTranspose_eq_transpose_of_trivial] using hP.mul_mul_conjTranspose_same H

private theorem residual_congruence {P : Matrix n n ℝ} {R : Matrix p p ℝ}
    (hP : P.PosSemidef) (hR : R.PosDef) (H : Matrix p n ℝ) :
    let S := H * P * Hᵀ + R
    let K := P * Hᵀ * S⁻¹
    let B := fromBlocks (1 : Matrix n n ℝ) (-K) (0 : Matrix p n ℝ) (1 : Matrix p p ℝ)
    B * fromBlocks P (P * Hᵀ) (H * P) S * Bᵀ = fromBlocks ((1 - K * H) * P) 0 0 S := by
  intro S K B
  have hS := innovation_posDef hP hR H
  have hKS : K * S = P * Hᵀ := Matrix.nonsing_inv_mul_cancel_right S _
    ((Matrix.isUnit_iff_isUnit_det _).1 hS.isUnit)
  have htP : Pᵀ = P := by simpa only [conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
  have htS : Sᵀ = S := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS.posSemidef.isHermitian.eq
  have hSK : S * Kᵀ = H * P := by
    simpa only [Matrix.transpose_mul, htP, htS, Matrix.transpose_transpose] using
      congrArg Matrix.transpose hKS
  simp [B, fromBlocks_multiply, fromBlocks_transpose, Matrix.neg_mul, Matrix.mul_neg, hKS, hSK,
    Matrix.add_mul, Matrix.mul_assoc, sub_eq_add_neg]

private theorem preserve_linear {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (M : Matrix ι κ ℝ) {P : Matrix κ κ ℝ} (hP : P.PosSemidef) :
    MeasurePreserving (toEuclideanLin M) (multivariateGaussian 0 P)
      (multivariateGaussian 0 (M * P * Mᵀ)) :=
  ⟨(continuous_toEuclideanLin _).measurable, by
    rw [map_toEuclideanLin_multivariateGaussian _ _ hP, map_zero]⟩

private noncomputable def splitError (H : Matrix p n ℝ) (R : Matrix p p ℝ) (P : Matrix n n ℝ)
    (q : Vec n × Vec p) : Vec p × Vec n :=
  let e := toEuclideanLin H q.1 + q.2
  let S := H * P * Hᵀ + R
  (toEuclideanLin (CFC.sqrt S)⁻¹ e, q.1 - toEuclideanLin (P * Hᵀ * S⁻¹) e)

private theorem preserve_splitError {P : Matrix n n ℝ} {R : Matrix p p ℝ}
    (hP : P.PosSemidef) (hR : R.PosDef) (H : Matrix p n ℝ) :
    let K := P * Hᵀ * (H * P * Hᵀ + R)⁻¹
    MeasurePreserving (splitError H R P)
      ((multivariateGaussian 0 P).prod (multivariateGaussian 0 R))
      ((multivariateGaussian 0 (1 : Matrix p p ℝ)).prod
        (multivariateGaussian 0 ((1 - K * H) * P))) := by
  intro K
  let S := H * P * Hᵀ + R
  let T := (1 - K * H) * P
  let A := fromBlocks (1 : Matrix n n ℝ) (0 : Matrix n p ℝ) H (1 : Matrix p p ℝ)
  let B := fromBlocks (1 : Matrix n n ℝ) (-K) (0 : Matrix p n ℝ) (1 : Matrix p p ℝ)
  let c := (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := n) (κ := p)).toHomeomorph.toMeasurableEquiv
  have hcat {U : Matrix n n ℝ} {V : Matrix p p ℝ} (hu : U.PosSemidef) (hv : V.PosSemidef) :
      MeasurePreserving c.symm ((multivariateGaussian 0 U).prod (multivariateGaussian 0 V))
        (multivariateGaussian 0 (fromBlocks U 0 0 V)) := by
    refine ⟨c.symm.measurable, ?_⟩
    have hz : (EuclideanSpace.sumEquivProd (𝕜 := ℝ)).symm ((0 : Vec n), (0 : Vec p)) = 0 := by
      ext i
      cases i <;> rfl
    exact (map_sumEquivProd_symm_prod_multivariateGaussian (0 : Vec n) (0 : Vec p) hu hv).trans
      (congrArg (fun z => multivariateGaussian z (fromBlocks U 0 0 V)) hz)
  have hA := preserve_linear A (posSemidef_fromBlocks_zero hP hR.posSemidef)
  rw [show A * _ * Aᵀ = _ from fromBlocks_one_zero_mul_mul_transpose P R H] at hA
  have hB := preserve_linear B (posSemidef_fromBlocks_linear hP hR.posSemidef H)
  rw [show B * _ * Bᵀ = _ from residual_congruence hP hR H] at hB
  have hT : T.PosSemidef := update_valid H (0 : Vec p) (b := ⟨0, P⟩) hP hR
  have hS : S.PosDef := innovation_posDef hP hR H
  have h := (((measurePreserving_whitenMultivariateGaussian hS).prod
    (MeasurePreserving.id (multivariateGaussian 0 T))).comp
    (Measure.measurePreserving_swap (μ := multivariateGaussian 0 T)
      (ν := multivariateGaussian 0 S))).comp
    (((hcat hT hS.posSemidef).symm).comp (hB.comp (hA.comp (hcat hP hR.posSemidef))))
  convert h using 1
  funext q
  rcases q with ⟨x, v⟩
  change splitError H R P (x, v) = Prod.map (toEuclideanLin (CFC.sqrt S)⁻¹) id
    (Prod.swap (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (toEuclideanLin B
      (toEuclideanLin A ((EuclideanSpace.sumEquivProd (𝕜 := ℝ)).symm (x, v))))))
  rw [show toEuclideanLin A ((EuclideanSpace.sumEquivProd (𝕜 := ℝ)).symm (x, v)) = _ from
    toEuclideanLin_fromBlocks_sumEquivProd_symm 1 0 H 1 x v]
  rw [show B = fromBlocks 1 (-K) 0 1 from rfl, toEuclideanLin_fromBlocks_sumEquivProd_symm]
  simp only [splitError, toEuclideanLin_one_apply, map_zero, LinearMap.zero_apply, add_zero,
    zero_add, map_neg, LinearMap.neg_apply, sub_eq_add_neg]
  rfl

section Paths

variable {E U V : Type*} [MeasurableSpace E] [MeasurableSpace U] [MeasurableSpace V]

private def outputs (f : ℕ → E × U → V × E) :
    (k t : ℕ) → E × (Fin k → U) → (Fin k → V)
  | 0, _, _ => Fin.elim0
  | k + 1, t, q =>
    let s := f t (q.1, q.2 0)
    Fin.cons s.1 (outputs f k (t + 1) (s.2, fun i => q.2 i.succ))

private theorem preserve_uncons {X : Type*} [MeasurableSpace X] (ν : Measure X) [SigmaFinite ν]
    (k : ℕ) : MeasurePreserving (fun z : Fin (k + 1) → X => (z 0, fun i : Fin k => z i.succ))
      (Measure.pi fun _ => ν) (ν.prod (Measure.pi fun _ => ν)) := by
  convert measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) 0 using 1
  funext z
  change (z 0, _) = (z 0, fun i => z ((0 : Fin (k + 1)).succAbove i))
  simp

private theorem preserve_cons {X : Type*} [MeasurableSpace X] (ν : Measure X) [SigmaFinite ν]
    (k : ℕ) : MeasurePreserving (fun q : X × (Fin k → X) => Fin.cons q.1 q.2)
      (ν.prod (Measure.pi fun _ => ν)) (Measure.pi fun _ => ν) := by
  convert (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) 0).symm using 1
  funext q
  exact (Fin.insertNth_zero' q.1 q.2).symm

private theorem preserve_outputs (f : ℕ → E × U → V × E) (π : ℕ → Measure E)
    [∀ t, IsProbabilityMeasure (π t)] (ν : Measure U) [IsProbabilityMeasure ν]
    (ρ : Measure V) [IsProbabilityMeasure ρ]
    {N : ℕ} (hf : ∀ t < N, MeasurePreserving (f t) ((π t).prod ν) (ρ.prod (π (t + 1))))
    (k t : ℕ) (ht : t + k ≤ N) :
    MeasurePreserving (outputs f k t) ((π t).prod (Measure.pi fun _ => ν))
      (Measure.pi fun _ => ρ) := by
  induction k generalizing t with
  | zero =>
    refine ⟨measurable_const, ?_⟩
    change Measure.map (fun _ => (Fin.elim0 : Fin 0 → V)) _ = _
    rw [Measure.map_const, measure_univ, one_smul, Measure.pi_of_empty _ Fin.elim0]
  | succ k ih =>
    let tail := Measure.pi fun _ : Fin k => ν
    have a := (MeasurePreserving.id (π t)).prod (preserve_uncons ν k)
    have b := (measurePreserving_prodAssoc (π t) ν tail).symm
    have c := (hf t (by omega)).prod (MeasurePreserving.id tail)
    have d := measurePreserving_prodAssoc ρ (π (t + 1)) tail
    have e := (MeasurePreserving.id ρ).prod (ih (t + 1) (by omega))
    exact (preserve_cons ρ k).comp (e.comp (d.comp (c.comp (b.comp a))))

omit [MeasurableSpace E] [MeasurableSpace U] [MeasurableSpace V] in
private theorem outputs_eq (f : ℕ → E × U → V × E) (x : ℕ → E) (v : ℕ → U) (z : ℕ → V)
    {N : ℕ} (hf : ∀ t < N, f t (x t, v t) = (z t, x (t + 1))) (k t : ℕ) (h : t + k ≤ N) :
    outputs f k t (x t, fun i => v (t + i)) = fun i : Fin k => z (t + i) := by
  induction k generalizing t with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    have he : (fun i : Fin k => v (t + (i.succ : ℕ))) = fun i : Fin k => v (t + 1 + i) := by
      funext i
      congr 1
      simp only [Fin.val_succ]
      omega
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [outputs, hf t (by omega)]
    · simp only [outputs, Fin.val_zero, Nat.add_zero, hf t (by omega), Fin.cons_succ, he]
      rw [ih (t + 1) (by omega)]
      change z (t + 1 + j.val) = z (t + (j.val + 1))
      exact congrArg z (by omega)

end Paths

/-- **Product law of normalized Kalman innovations.** Start a constant-state filter with centered
Gaussian error of covariance `P 0` independent of the complete finite sequence of independent
centered Gaussian noises of covariance `R`. For deterministic regressors, suppose the Kalman error
and covariance updates hold at each time `t < N`. The joint law of the `N` normalized innovations
is the product of standard Gaussian laws. The initial covariance may be singular; the observation
covariance is positive definite. The product input law expresses independence and Gaussianity.

Sources: B. D. O. Anderson and J. B. Moore, *Optimal Filtering* (1979), §5.3, Theorem 3.1,
and §5.4, equation (4.13). -/
theorem hasLaw_normalizedInnovationPath {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (N : ℕ) (H : ℕ → Matrix p n ℝ) {R : Matrix p p ℝ} (hR : R.PosDef)
    (P : ℕ → Matrix n n ℝ) (hP : (P 0).PosSemidef)
    (x : ℕ → Ω → EuclideanSpace ℝ n) (v : ℕ → Ω → EuclideanSpace ℝ p)
    (hinput : HasLaw (fun ω => (x 0 ω, fun i : Fin N => v i ω))
      ((multivariateGaussian 0 (P 0)).prod (Measure.pi fun _ => multivariateGaussian 0 R)) μ) :
    let S := fun t => H t * P t * (H t)ᵀ + R
    let K := fun t => P t * (H t)ᵀ * (S t)⁻¹
    let e := fun t ω => toEuclideanLin (H t) (x t ω) + v t ω
    (∀ t < N, P (t + 1) = (1 - K t * H t) * P t) →
    (∀ t < N, ∀ ω, x (t + 1) ω = x t ω - toEuclideanLin (K t) (e t ω)) →
    HasLaw (fun ω (i : Fin N) => toEuclideanLin (CFC.sqrt (S i))⁻¹ (e i ω))
      (Measure.pi fun _ => multivariateGaussian 0 (1 : Matrix p p ℝ)) μ := by
  intro S K e hcov hx
  have hp (t) (ht : t ≤ N) : (P t).PosSemidef := by
    induction t with
    | zero => exact hP
    | succ t ih =>
      rw [hcov t (by omega)]
      exact update_valid (H t) (0 : Vec p) (b := ⟨0, P t⟩) (ih (by omega)) hR
  let f := fun t => splitError (H t) R (P t)
  have hf t (ht : t < N) : MeasurePreserving (f t) ((multivariateGaussian 0 (P t)).prod
      (multivariateGaussian 0 R)) ((multivariateGaussian 0 (1 : Matrix p p ℝ)).prod
        (multivariateGaussian 0 (P (t + 1)))) := by
    rw [hcov t ht]
    exact preserve_splitError (hp t ht.le) hR (H t)
  have hout := (preserve_outputs f (fun t => multivariateGaussian 0 (P t))
    (multivariateGaussian 0 R) (multivariateGaussian 0 (1 : Matrix p p ℝ)) hf N 0
    (by omega)).fun_comp_hasLaw hinput
  apply hout.congr
  filter_upwards [] with ω
  symm
  simpa only [Nat.zero_add] using outputs_eq f (fun t => x t ω) (fun t => v t ω)
    (fun t => toEuclideanLin (CFC.sqrt (S t))⁻¹ (e t ω))
    (fun t ht => Prod.ext rfl (hx t ht ω).symm) N 0 (by omega)

end Cslib.MachineLearning.Sequence.KalmanFilter
