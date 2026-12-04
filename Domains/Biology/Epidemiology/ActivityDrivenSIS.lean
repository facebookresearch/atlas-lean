/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
import MathlibExt.LinearAlgebra.Matrix.MMatrix
import MathlibExt.LinearAlgebra.Matrix.PerronFrobenius
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Degree-based mean-field threshold of the activity-driven SIS epidemic

TODO
-/

@[expose] public section

open Finset Set Filter Matrix
open scoped Topology

namespace Domains.Biology.Epidemiology.ActivityDrivenSIS

/-- **Parameters of the activity-driven SIS epidemic.** TODO -/
structure Parameters (ι : Type*) where
  /-- The number of nodes `n`. -/
  n : ℕ
  /-- The infection probability `β` along an edge. -/
  β : ℝ
  /-- The recovery probability `δ`. -/
  δ : ℝ
  /-- The degree of the nodes of each class. -/
  deg : ι → ℕ
  /-- The fraction `m_d` of the nodes in each class. -/
  m : ι → ℝ
  /-- The activation probability `π_{d,S}` of a susceptible node of each class. -/
  πS : ι → ℝ
  /-- The activation probability `π_{d,X}` of an infected node of each class. -/
  πX : ι → ℝ

namespace Parameters

variable {ι : Type*} [Fintype ι] (P : Parameters ι)

-- `d̄ = d / (n - 1)` for the degree `d` of class `i` (`0` when `n = 1`, as `x / 0 = 0`).
noncomputable def degFrac (i : ι) : ℝ := P.deg i / (P.n - 1)

-- The infection matrix `B_{dt} = n m_t β [1 - (1 - π_{d,S} d̄) (1 - π_{t,X} t̄)]`.
noncomputable def infectionMatrix : Matrix ι ι ℝ := fun d t =>
  P.n * P.m t * P.β * (1 - (1 - P.πS d * P.degFrac d) * (1 - P.πX t * P.degFrac t))

/-- **Degree-based mean-field map of the activity-driven SIS epidemic.** TODO -/
noncomputable def dbmfMap (x : ι → ℝ) : ι → ℝ := fun d =>
  (1 - P.δ) * x d + (1 - x d) * (P.infectionMatrix *ᵥ x) d

/-- **Threshold matrix of the activity-driven SIS epidemic.** TODO -/
noncomputable def thresholdMatrix [DecidableEq ι] : Matrix ι ι ℝ :=
  (1 - P.δ) • (1 : Matrix ι ι ℝ) + P.infectionMatrix

-- The average degree `d_avg = ∑_d m_d d`.
noncomputable def avgDegree : ℝ := ∑ d, P.m d * P.deg d

-- The maximum degree `d_max` (`0` when there is no class).
def maxDegree : ℕ := Finset.univ.sup P.deg

/-! ### The standing hypotheses and the entries of `B` -/

-- The hypotheses of the threshold theorem, gathered for the proofs.
private structure Hyps : Prop where
  δ_pos : 0 < P.δ
  δ_le_one : P.δ ≤ 1
  β_pos : 0 < P.β
  πS_pos : ∀ d, 0 < P.πS d
  πS_le_one : ∀ d, P.πS d ≤ 1
  πX_pos : ∀ d, 0 < P.πX d
  πX_le_one : ∀ d, P.πX d ≤ 1
  m_pos : ∀ d, 0 < P.m d
  sum_m : ∑ d, P.m d = 1
  deg_lt : ∀ d, P.deg d < P.n
  row : P.β * P.n * (P.avgDegree + P.maxDegree) / (P.n - 1) ≤ 1

variable {P}

private theorem Hyps.one_le_n (h : Hyps P) (i : ι) : (1 : ℝ) ≤ P.n := by
  have := h.deg_lt i
  exact_mod_cast Nat.one_le_of_lt this

private theorem Hyps.degFrac_nonneg (h : Hyps P) (i : ι) : 0 ≤ P.degFrac i :=
  div_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (h.one_le_n i))

private theorem Hyps.degFrac_le_one (h : Hyps P) (i : ι) : P.degFrac i ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (sub_nonneg.2 (h.one_le_n i))
  have : P.deg i + 1 ≤ P.n := h.deg_lt i
  have : (P.deg i : ℝ) + 1 ≤ P.n := by exact_mod_cast this
  linarith

private theorem Hyps.degFrac_pos (h : Hyps P) {i : ι} (hi : 1 ≤ P.deg i) : 0 < P.degFrac i := by
  have h1 : (1 : ℝ) ≤ P.deg i := by exact_mod_cast hi
  have : P.deg i + 1 ≤ P.n := h.deg_lt i
  have h2 : (P.deg i : ℝ) + 1 ≤ P.n := by exact_mod_cast this
  exact div_pos (by linarith) (by linarith)

omit [Fintype ι] in
private theorem degFrac_eq_zero {i : ι} (hi : P.deg i = 0) : P.degFrac i = 0 := by
  simp [degFrac, hi]

-- `a = π_{d,S} d̄` and `b = π_{t,X} t̄` lie in `[0, 1]`.
private theorem Hyps.aS_mem (h : Hyps P) (i : ι) :
    0 ≤ P.πS i * P.degFrac i ∧ P.πS i * P.degFrac i ≤ 1 :=
  ⟨mul_nonneg (h.πS_pos i).le (h.degFrac_nonneg i),
    (mul_le_of_le_one_left (h.degFrac_nonneg i) (h.πS_le_one i)).trans (h.degFrac_le_one i)⟩

private theorem Hyps.bX_mem (h : Hyps P) (i : ι) :
    0 ≤ P.πX i * P.degFrac i ∧ P.πX i * P.degFrac i ≤ 1 :=
  ⟨mul_nonneg (h.πX_pos i).le (h.degFrac_nonneg i),
    (mul_le_of_le_one_left (h.degFrac_nonneg i) (h.πX_le_one i)).trans (h.degFrac_le_one i)⟩

private theorem Hyps.coeff_pos (h : Hyps P) (t : ι) : 0 < (P.n : ℝ) * P.m t * P.β :=
  mul_pos (mul_pos (by linarith [h.one_le_n t]) (h.m_pos t)) h.β_pos

private theorem Hyps.infectionMatrix_nonneg (h : Hyps P) (d t : ι) :
    0 ≤ P.infectionMatrix d t := by
  obtain ⟨ha0, ha1⟩ := h.aS_mem d
  obtain ⟨hb0, hb1⟩ := h.bX_mem t
  refine mul_nonneg (h.coeff_pos t).le ?_
  have : (1 - P.πS d * P.degFrac d) * (1 - P.πX t * P.degFrac t) ≤ 1 :=
    (mul_le_of_le_one_left (by linarith) (by linarith)).trans (by linarith)
  linarith

private theorem Hyps.infectionMatrix_le (h : Hyps P) (d t : ι) :
    P.infectionMatrix d t ≤ P.n * P.m t * P.β * (P.degFrac d + P.degFrac t) := by
  obtain ⟨ha0, ha1⟩ := h.aS_mem d
  obtain ⟨hb0, hb1⟩ := h.bX_mem t
  refine mul_le_mul_of_nonneg_left ?_ (h.coeff_pos t).le
  have h1 : P.πS d * P.degFrac d ≤ P.degFrac d :=
    mul_le_of_le_one_left (h.degFrac_nonneg d) (h.πS_le_one d)
  have h2 : P.πX t * P.degFrac t ≤ P.degFrac t :=
    mul_le_of_le_one_left (h.degFrac_nonneg t) (h.πX_le_one t)
  nlinarith [mul_nonneg ha0 hb0]

private theorem Hyps.infectionMatrix_pos (h : Hyps P) {d t : ι}
    (hdt : 1 ≤ P.deg d ∨ 1 ≤ P.deg t) : 0 < P.infectionMatrix d t := by
  obtain ⟨ha0, ha1⟩ := h.aS_mem d
  obtain ⟨hb0, hb1⟩ := h.bX_mem t
  refine mul_pos (h.coeff_pos t) ?_
  rcases hdt with hd | ht
  · have ha : 0 < P.πS d * P.degFrac d := mul_pos (h.πS_pos d) (h.degFrac_pos hd)
    nlinarith
  · have hb : 0 < P.πX t * P.degFrac t := mul_pos (h.πX_pos t) (h.degFrac_pos ht)
    nlinarith

omit [Fintype ι] in
private theorem infectionMatrix_eq_zero {d t : ι} (hd : P.deg d = 0) (ht : P.deg t = 0) :
    P.infectionMatrix d t = 0 := by
  simp [infectionMatrix, degFrac_eq_zero hd, degFrac_eq_zero ht]

-- Row sums of `B` are at most `β n (d_avg + d_max) / (n - 1)`, hence at most `1`.
private theorem Hyps.sum_infectionMatrix_le (h : Hyps P) (d : ι) :
    ∑ t, P.infectionMatrix d t ≤ P.β * P.n * (P.avgDegree + P.maxDegree) / (P.n - 1) := by
  calc ∑ t, P.infectionMatrix d t
      ≤ ∑ t, P.n * P.m t * P.β * (P.degFrac d + P.degFrac t) :=
        Finset.sum_le_sum fun t _ => h.infectionMatrix_le d t
    _ = P.β * P.n * (P.deg d + P.avgDegree) / (P.n - 1) := by
        simp only [degFrac, avgDegree]
        have hs : ∀ t, (P.n : ℝ) * P.m t * P.β * (P.deg d / (P.n - 1) + P.deg t / (P.n - 1)) =
            P.β * P.n * (P.deg d / (P.n - 1) * P.m t + P.m t * P.deg t / (P.n - 1)) :=
          fun t => by ring
        rw [Finset.sum_congr rfl fun t _ => hs t, ← Finset.mul_sum, Finset.sum_add_distrib,
          ← Finset.mul_sum, h.sum_m, ← Finset.sum_div]
        ring
    _ ≤ P.β * P.n * (P.avgDegree + P.maxDegree) / (P.n - 1) := by
        refine div_le_div_of_nonneg_right ?_ (sub_nonneg.2 (h.one_le_n d))
        have hle : (P.deg d : ℝ) ≤ P.maxDegree := by
          exact_mod_cast Finset.le_sup (f := P.deg) (Finset.mem_univ d)
        have : 0 ≤ P.β * P.n := mul_nonneg h.β_pos.le (by linarith [h.one_le_n d])
        nlinarith

private theorem Hyps.sum_infectionMatrix_le_one (h : Hyps P) (d : ι) :
    ∑ t, P.infectionMatrix d t ≤ 1 :=
  (h.sum_infectionMatrix_le d).trans h.row

/-! ### Invariance of the box -/

omit [Fintype ι] in
private theorem mem_box_iff {x : ι → ℝ} : x ∈ Icc (0 : ι → ℝ) 1 ↔ ∀ d, 0 ≤ x d ∧ x d ≤ 1 := by
  simp only [Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
  exact ⟨fun h d => ⟨h.1 d, h.2 d⟩, fun h => ⟨fun d => (h d).1, fun d => (h d).2⟩⟩

private theorem Hyps.mulVec_nonneg (h : Hyps P) {x : ι → ℝ} (hx : 0 ≤ x) (d : ι) :
    0 ≤ (P.infectionMatrix *ᵥ x) d :=
  Finset.sum_nonneg fun t _ => mul_nonneg (h.infectionMatrix_nonneg d t) (hx t)

private theorem Hyps.mulVec_le (h : Hyps P) {x : ι → ℝ} (hx : x ∈ Icc (0 : ι → ℝ) 1) (d : ι) :
    (P.infectionMatrix *ᵥ x) d ≤ ∑ t, P.infectionMatrix d t := by
  rw [mem_box_iff] at hx
  exact Finset.sum_le_sum fun t _ =>
    mul_le_of_le_one_right (h.infectionMatrix_nonneg d t) (hx t).2

private theorem Hyps.mapsTo (h : Hyps P) :
    MapsTo P.dbmfMap (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1) := by
  intro x hx
  have hx0 : 0 ≤ x := hx.1
  have hB0 := h.mulVec_nonneg hx0
  have hB1 := fun d => (h.mulVec_le hx d).trans (h.sum_infectionMatrix_le_one d)
  rw [mem_box_iff] at hx ⊢
  intro d
  have := h.δ_pos
  have := h.δ_le_one
  obtain ⟨h0, h1⟩ := hx d
  constructor
  · simp only [dbmfMap]
    have : 0 ≤ (1 - x d) * (P.infectionMatrix *ᵥ x) d := mul_nonneg (by linarith) (hB0 d)
    nlinarith
  · simp only [dbmfMap]
    nlinarith [hB1 d, hB0 d]

/-! ### The map, the threshold matrix and irreducibility -/

private theorem dbmfMap_zero : P.dbmfMap 0 = 0 := by
  funext d
  simp [dbmfMap]

private theorem continuous_dbmfMap : Continuous P.dbmfMap := by
  refine continuous_pi fun d => ?_
  have hB : Continuous fun x : ι → ℝ => (P.infectionMatrix *ᵥ x) d :=
    (continuous_apply d).comp (continuous_const.matrix_mulVec continuous_id)
  exact (continuous_const.mul (continuous_apply d)).add
    ((continuous_const.sub (continuous_apply d)).mul hB)

omit [Fintype ι] in
private theorem infectionMatrix_eq_zero_of_forall (h0 : ∀ d, P.deg d = 0) :
    P.infectionMatrix = 0 := by
  ext d t
  exact infectionMatrix_eq_zero (h0 d) (h0 t)

private theorem dbmfMap_of_forall (h0 : ∀ d, P.deg d = 0) (x : ι → ℝ) :
    P.dbmfMap x = (1 - P.δ) • x := by
  funext d
  simp [dbmfMap, infectionMatrix_eq_zero_of_forall h0]

variable [DecidableEq ι]

omit [Fintype ι] in
private theorem thresholdMatrix_apply (d t : ι) :
    P.thresholdMatrix d t = (if d = t then 1 - P.δ else 0) + P.infectionMatrix d t := by
  simp [thresholdMatrix, Matrix.one_apply]

private theorem thresholdMatrix_mulVec (x : ι → ℝ) :
    P.thresholdMatrix *ᵥ x = (1 - P.δ) • x + P.infectionMatrix *ᵥ x := by
  simp [thresholdMatrix, Matrix.add_mulVec, Matrix.smul_mulVec]

-- `f(x) = F x - x ∘ (B x)`.
private theorem dbmfMap_eq_sub (x : ι → ℝ) :
    P.dbmfMap x = P.thresholdMatrix *ᵥ x - fun d => x d * (P.infectionMatrix *ᵥ x) d := by
  funext d
  simp only [dbmfMap, thresholdMatrix_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

private theorem Hyps.thresholdMatrix_nonneg (h : Hyps P) (d t : ι) :
    0 ≤ P.thresholdMatrix d t := by
  rw [thresholdMatrix_apply]
  have := h.infectionMatrix_nonneg d t
  split_ifs <;> linarith [h.δ_le_one]

private theorem Hyps.infectionMatrix_le_thresholdMatrix (h : Hyps P) (d t : ι) :
    P.infectionMatrix d t ≤ P.thresholdMatrix d t := by
  rw [thresholdMatrix_apply]
  split_ifs <;> linarith [h.δ_le_one]

-- With a class of positive degree, `F` is irreducible: `F_{dt} > 0` unless both degrees are
-- `0`, and then `(F²)_{dt} ≥ F_{dp} F_{pt} > 0`.
private theorem Hyps.isIrreducible (h : Hyps P) {p : ι} (hp : 1 ≤ P.deg p) :
    P.thresholdMatrix.IsIrreducible := by
  have hF : ∀ {d t : ι}, 1 ≤ P.deg d ∨ 1 ≤ P.deg t → 0 < P.thresholdMatrix d t := fun hdt =>
    (h.infectionMatrix_pos hdt).trans_le (h.infectionMatrix_le_thresholdMatrix _ _)
  refine (isIrreducible_iff_exists_pow_pos h.thresholdMatrix_nonneg).2 fun d t => ?_
  by_cases hdt : 1 ≤ P.deg d ∨ 1 ≤ P.deg t
  · exact ⟨1, one_pos, by rw [pow_one]; exact hF hdt⟩
  · refine ⟨2, two_pos, ?_⟩
    rw [pow_two, Matrix.mul_apply]
    exact (mul_pos (hF (Or.inr hp)) (hF (Or.inl hp))).trans_le
      (Finset.single_le_sum (f := fun s => P.thresholdMatrix d s * P.thresholdMatrix s t)
        (fun s _ => mul_nonneg (h.thresholdMatrix_nonneg d s) (h.thresholdMatrix_nonneg s t))
        (Finset.mem_univ p))

/-! ### Perron–Frobenius vectors of `F` -/

-- The spectral radius is at most `r ≥ 0` when every eigenvalue has modulus at most `r`.
private theorem spectralRadius_le_ofReal {K : Matrix ι ι ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ μ : ℂ, (μ • (1 : Matrix ι ι ℂ) - K.map Complex.ofReal).det = 0 → ‖μ‖ ≤ r) :
    spectralRadius ℂ (K.map (algebraMap ℝ ℂ)) ≤ ENNReal.ofReal r := by
  classical
  refine iSup₂_le fun μ hμ => ?_
  rw [quasispectrum_eq_spectrum_union_zero, Set.mem_union, Set.mem_singleton_iff] at hμ
  rcases hμ with hμ | rfl
  · rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      Algebra.algebraMap_eq_smul_one] at hμ
    have h1 : ‖μ‖₊ ≤ r.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr, coe_nnNorm]
      exact h μ hμ
    exact ENNReal.coe_le_coe.2 h1
  · simp

-- For `ρ(F) ≤ 1`, a positive left eigenvector `w` of `F` with eigenvalue `r ≤ 1`.
private theorem Hyps.exists_left_perron (h : Hyps P) {p : ι} (hp : 1 ≤ P.deg p)
    (hρ : spectralRadius ℂ (P.thresholdMatrix.map (algebraMap ℝ ℂ)) ≤ 1) :
    ∃ r : ℝ, ∃ w : ι → ℝ, r ≤ 1 ∧ (∀ d, 0 < w d) ∧ P.thresholdMatrixᵀ *ᵥ w = r • w := by
  have : Nonempty ι := ⟨p⟩
  obtain ⟨r, w, hr, hw, hFw, -⟩ := (h.isIrreducible hp).transpose.perron_frobenius
  refine ⟨r, w, ?_, hw, hFw⟩
  have hle := le_spectralRadius_of_smul_le_mulVec (K := P.thresholdMatrixᵀ)
    (fun i j => h.thresholdMatrix_nonneg j i) (fun i => (hw i).le)
    (fun h0 => (hw p).ne' (by simp [h0])) hr.le hFw.ge
  rw [transpose_map, spectralRadius_transpose] at hle
  exact ENNReal.ofReal_le_one.1 (hle.trans hρ)

-- For `ρ(F) > 1`, a positive right eigenvector `v` of `F` with eigenvalue `r > 1`.
private theorem Hyps.exists_right_perron (h : Hyps P) {p : ι} (hp : 1 ≤ P.deg p)
    (hρ : 1 < spectralRadius ℂ (P.thresholdMatrix.map (algebraMap ℝ ℂ))) :
    ∃ r : ℝ, ∃ v : ι → ℝ, 1 < r ∧ (∀ d, 0 < v d) ∧ P.thresholdMatrix *ᵥ v = r • v := by
  have : Nonempty ι := ⟨p⟩
  obtain ⟨r, v, hr, hv, hFv, hbound⟩ := (h.isIrreducible hp).perron_frobenius
  exact ⟨r, v, ENNReal.one_lt_ofReal.1 (hρ.trans_le (spectralRadius_le_ofReal hr.le hbound)),
    hv, hFv⟩

-- With every degree `0`, `F = (1 - δ) I` has spectral radius `1 - δ ≤ 1`.
private theorem Hyps.spectralRadius_le_one_of_forall (h : Hyps P) [Nonempty ι]
    (h0 : ∀ d, P.deg d = 0) :
    spectralRadius ℂ (P.thresholdMatrix.map (algebraMap ℝ ℂ)) ≤ 1 := by
  have hF : P.thresholdMatrix = (1 - P.δ) • (1 : Matrix ι ι ℝ) := by
    simp [thresholdMatrix, infectionMatrix_eq_zero_of_forall h0]
  rw [hF, spectralRadius_eq_of_unital, spectrum_smul_one]
  refine iSup₂_le fun μ hμ => ?_
  rw [Set.mem_singleton_iff] at hμ
  subst hμ
  have h1 : ‖((1 - P.δ : ℝ) : ℂ)‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs, NNReal.coe_one,
      abs_le]
    constructor <;> linarith [h.δ_pos, h.δ_le_one]
  exact_mod_cast h1

/-! ### Below the threshold: a linear Lyapunov function -/

-- `w ⬝ f(x) = (Fᵀ w) ⬝ x - ∑_d w_d x_d (B x)_d`.
private theorem dotProduct_dbmfMap (w x : ι → ℝ) :
    w ⬝ᵥ P.dbmfMap x =
      (P.thresholdMatrixᵀ *ᵥ w) ⬝ᵥ x - ∑ d, w d * (x d * (P.infectionMatrix *ᵥ x) d) := by
  rw [dbmfMap_eq_sub, dotProduct_sub, dotProduct_mulVec, mulVec_transpose]
  rfl

omit [DecidableEq ι] in
private theorem exists_pos_of_ne_zero {x : ι → ℝ} (hx : 0 ≤ x) (hx0 : x ≠ 0) :
    ∃ t, 0 < x t := by
  by_contra hc
  push Not at hc
  exact hx0 (funext fun d => le_antisymm (hc d) (hx d))

omit [DecidableEq ι] in
private theorem Hyps.mulVec_pos (h : Hyps P) {x : ι → ℝ} (hx : 0 ≤ x) {d t : ι}
    (hdt : 1 ≤ P.deg d ∨ 1 ≤ P.deg t) (ht : 0 < x t) : 0 < (P.infectionMatrix *ᵥ x) d :=
  (mul_pos (h.infectionMatrix_pos hdt) ht).trans_le
    (Finset.single_le_sum (f := fun s => P.infectionMatrix d s * x s)
      (fun s _ => mul_nonneg (h.infectionMatrix_nonneg d s) (hx s)) (Finset.mem_univ t))

omit [DecidableEq ι] in
private theorem dotProduct_nonneg_of_nonneg {w x : ι → ℝ} (hw : ∀ d, 0 < w d) (hx : 0 ≤ x) :
    0 ≤ w ⬝ᵥ x :=
  Finset.sum_nonneg fun d _ => mul_nonneg (hw d).le (hx d)

omit [DecidableEq ι] in
private theorem dotProduct_pos_of_pos {w x : ι → ℝ} (hw : ∀ d, 0 < w d) (hx : 0 ≤ x) {t : ι}
    (ht : 0 < x t) : 0 < w ⬝ᵥ x :=
  (mul_pos (hw t) ht).trans_le (Finset.single_le_sum (f := fun d => w d * x d)
    (fun d _ => mul_nonneg (hw d).le (hx d)) (Finset.mem_univ t))

-- For `ρ(F) ≤ 1` there is `w > 0` with `w ⬝ f(x) ≤ w ⬝ x` on the box and
-- `w ⬝ f(f(x)) < w ⬝ x` for `x ≠ 0` there.
private theorem Hyps.exists_weight (h : Hyps P) [Nonempty ι]
    (hρ : spectralRadius ℂ (P.thresholdMatrix.map (algebraMap ℝ ℂ)) ≤ 1) :
    ∃ w : ι → ℝ, (∀ d, 0 < w d) ∧
      (∀ x ∈ Icc (0 : ι → ℝ) 1, w ⬝ᵥ P.dbmfMap x ≤ w ⬝ᵥ x) ∧
      ∀ x ∈ Icc (0 : ι → ℝ) 1, x ≠ 0 → w ⬝ᵥ P.dbmfMap (P.dbmfMap x) < w ⬝ᵥ x := by
  by_cases hp : ∃ p, 1 ≤ P.deg p
  · obtain ⟨p, hp⟩ := hp
    obtain ⟨r, w, hr1, hw, hFw⟩ := h.exists_left_perron hp hρ
    have key : ∀ x, w ⬝ᵥ P.dbmfMap x =
        r * (w ⬝ᵥ x) - ∑ d, w d * (x d * (P.infectionMatrix *ᵥ x) d) := fun x => by
      rw [dotProduct_dbmfMap, hFw, smul_dotProduct, smul_eq_mul]
    have hφ : ∀ x ∈ Icc (0 : ι → ℝ) 1,
        0 ≤ ∑ d, w d * (x d * (P.infectionMatrix *ᵥ x) d) := fun x hx =>
      Finset.sum_nonneg fun d _ =>
        mul_nonneg (hw d).le (mul_nonneg (hx.1 d) (h.mulVec_nonneg hx.1 d))
    have hdec : ∀ x ∈ Icc (0 : ι → ℝ) 1, w ⬝ᵥ P.dbmfMap x ≤ w ⬝ᵥ x := fun x hx => by
      rw [key]
      nlinarith [hφ x hx, dotProduct_nonneg_of_nonneg hw hx.1]
    have hstr : ∀ x ∈ Icc (0 : ι → ℝ) 1, ∀ q, 1 ≤ P.deg q → 0 < x q →
        w ⬝ᵥ P.dbmfMap x < w ⬝ᵥ x := by
      intro x hx q hq hxq
      have hpos : 0 < ∑ d, w d * (x d * (P.infectionMatrix *ᵥ x) d) :=
        (mul_pos (hw q) (mul_pos hxq (h.mulVec_pos hx.1 (Or.inl hq) hxq))).trans_le
          (Finset.single_le_sum (f := fun d => w d * (x d * (P.infectionMatrix *ᵥ x) d))
            (fun d _ => mul_nonneg (hw d).le (mul_nonneg (hx.1 d) (h.mulVec_nonneg hx.1 d)))
            (Finset.mem_univ q))
      rw [key]
      nlinarith [dotProduct_nonneg_of_nonneg hw hx.1]
    refine ⟨w, hw, hdec, fun x hx hx0 => ?_⟩
    have hfx := h.mapsTo hx
    by_cases hq : ∃ q, 1 ≤ P.deg q ∧ 0 < x q
    · obtain ⟨q, hq, hxq⟩ := hq
      exact (hdec _ hfx).trans_lt (hstr x hx q hq hxq)
    · push Not at hq
      obtain ⟨t, ht⟩ := exists_pos_of_ne_zero hx.1 hx0
      have hxp : x p = 0 := le_antisymm (hq p hp) (hx.1 p)
      have hfp : 0 < P.dbmfMap x p := by
        simp only [dbmfMap, hxp, mul_zero, sub_zero, one_mul, zero_add]
        exact h.mulVec_pos hx.1 (Or.inl hp) ht
      exact (hstr _ hfx p hp hfp).trans_le (hdec x hx)
  · push Not at hp
    have h0 : ∀ d, P.deg d = 0 := fun d => by have := hp d; omega
    have hδ := h.δ_pos
    have hδ1 := h.δ_le_one
    refine ⟨fun _ => 1, fun _ => one_pos, fun x hx => ?_, fun x hx hx0 => ?_⟩
    · rw [dbmfMap_of_forall h0, dotProduct_smul, smul_eq_mul]
      nlinarith [dotProduct_nonneg_of_nonneg (fun _ => one_pos) hx.1]
    · rw [dbmfMap_of_forall h0, dbmfMap_of_forall h0, smul_smul, dotProduct_smul, smul_eq_mul]
      obtain ⟨t, ht⟩ := exists_pos_of_ne_zero hx.1 hx0
      have hpos := dotProduct_pos_of_pos (fun _ => one_pos) hx.1 ht
      have : (1 - P.δ) * (1 - P.δ) < 1 := by nlinarith
      nlinarith

omit [Fintype ι] [DecidableEq ι] in
-- Discrete Lyapunov convergence: on a compact invariant set, a continuous `V` that does not
-- increase along `g` and decreases strictly in two steps away from `p` forces every orbit to `p`.
private theorem tendsto_iterate_of_lyapunov {E : Type*} [TopologicalSpace E] [T2Space E]
    {K : Set E} (hK : IsCompact K) {g : E → E} (hg : Continuous g) (hgK : MapsTo g K K)
    {V : E → ℝ} (hV : Continuous V) {p : E} (hdec : ∀ y ∈ K, V (g y) ≤ V y)
    (hstrict : ∀ y ∈ K, y ≠ p → V (g (g y)) < V y) {x : E} (hx : x ∈ K) :
    Tendsto (fun k => g^[k] x) atTop (𝓝 p) := by
  have hu : ∀ k, g^[k] x ∈ K := fun k => hgK.iterate k hx
  have hanti : Antitone fun k => V (g^[k] x) := by
    refine antitone_nat_of_succ_le fun k => ?_
    rw [Function.iterate_succ_apply']
    exact hdec _ (hu k)
  have hbdd : BddBelow (Set.range fun k => V (g^[k] x)) := by
    obtain ⟨b, hb⟩ := hK.bddBelow_image hV.continuousOn
    exact ⟨b, by rintro _ ⟨k, rfl⟩; exact hb ⟨_, hu k, rfl⟩⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  have hlim2 : Tendsto (fun k => V (g (g (g^[k] x)))) atTop (𝓝 (⨅ k, V (g^[k] x))) := by
    refine ((tendsto_add_atTop_iff_nat 2).2 hlim).congr fun k => ?_
    simp only [Function.iterate_succ_apply']
  refine hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hu) fun y hyK hy => ?_
  by_contra hne
  have e1 : V y = ⨅ k, V (g^[k] x) :=
    eq_of_nhds_neBot ((hy.continuousAt_comp hV.continuousAt).clusterPt.mono hlim)
  have e2 : V (g (g y)) = ⨅ k, V (g^[k] x) :=
    eq_of_nhds_neBot
      ((hy.continuousAt_comp (hV.comp (hg.comp hg)).continuousAt).clusterPt.mono hlim2)
  exact (hstrict y hyK hne).ne (e2.trans e1.symm)

-- Below the threshold: `0` is the only equilibrium in the box, it is Lyapunov stable
-- relative to the box, and it attracts every orbit from the box.
private theorem Hyps.below (h : Hyps P) [Nonempty ι]
    (hρ : spectralRadius ℂ (P.thresholdMatrix.map (algebraMap ℝ ℂ)) ≤ 1) :
    (∀ x ∈ Icc (0 : ι → ℝ) 1, P.dbmfMap x = x ↔ x = 0) ∧
    (∀ ε > 0, ∃ η > 0, ∀ x ∈ Icc (0 : ι → ℝ) 1, ‖x‖ < η → ∀ k, ‖P.dbmfMap^[k] x‖ < ε) ∧
    ∀ x ∈ Icc (0 : ι → ℝ) 1, Tendsto (fun k => P.dbmfMap^[k] x) atTop (𝓝 0) := by
  obtain ⟨w, hw, hdec, hstrict⟩ := h.exists_weight hρ
  refine ⟨fun x hx => ⟨fun hfx => ?_, fun hx0 => hx0 ▸ dbmfMap_zero⟩, fun ε hε => ?_,
    fun x hx => ?_⟩
  · by_contra hx0
    have := hstrict x hx hx0
    rw [hfx, hfx] at this
    exact lt_irrefl _ this
  · obtain ⟨d0, hd0⟩ := Finite.exists_min w
    have hc : 0 < w d0 := hw d0
    have hS : 0 < ∑ d, w d := Finset.sum_pos (fun d _ => hw d) Finset.univ_nonempty
    refine ⟨ε * w d0 / ∑ d, w d, by positivity, fun x hx hxη k => ?_⟩
    have hVk : ∀ j, w ⬝ᵥ P.dbmfMap^[j] x ≤ w ⬝ᵥ x := by
      intro j
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact (hdec _ (h.mapsTo.iterate j hx)).trans ih
    have hk : P.dbmfMap^[k] x ∈ Icc (0 : ι → ℝ) 1 := h.mapsTo.iterate k hx
    have hnorm : ‖P.dbmfMap^[k] x‖ ≤ (w ⬝ᵥ P.dbmfMap^[k] x) / w d0 := by
      refine (pi_norm_le_iff_of_nonneg
        (div_nonneg (dotProduct_nonneg_of_nonneg hw hk.1) hc.le)).2 fun d => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hk.1 d), le_div_iff₀ hc]
      calc P.dbmfMap^[k] x d * w d0 ≤ w d * P.dbmfMap^[k] x d := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hd0 d) (hk.1 d)
        _ ≤ w ⬝ᵥ P.dbmfMap^[k] x :=
            Finset.single_le_sum (f := fun d => w d * P.dbmfMap^[k] x d)
              (fun d _ => mul_nonneg (hw d).le (hk.1 d)) (Finset.mem_univ d)
    have hwx : w ⬝ᵥ x ≤ (∑ d, w d) * ‖x‖ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (hw d).le
      exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm x d))
    calc ‖P.dbmfMap^[k] x‖ ≤ (w ⬝ᵥ P.dbmfMap^[k] x) / w d0 := hnorm
      _ ≤ (∑ d, w d) * ‖x‖ / w d0 := by gcongr; exact (hVk k).trans hwx
      _ < (∑ d, w d) * (ε * w d0 / ∑ d, w d) / w d0 := by gcongr
      _ = ε := by field_simp
  · exact tendsto_iterate_of_lyapunov isCompact_Icc continuous_dbmfMap h.mapsTo
      (continuous_const.dotProduct continuous_id) hdec hstrict hx

/-! ### Above the threshold: the endemic equilibrium -/

omit [DecidableEq ι] in
private theorem Hyps.mulVec_mono (h : Hyps P) {x y : ι → ℝ} (hxy : x ≤ y) (d : ι) :
    (P.infectionMatrix *ᵥ x) d ≤ (P.infectionMatrix *ᵥ y) d :=
  Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hxy t) (h.infectionMatrix_nonneg d t)

-- The map `g(x)_d = (B x)_d / (δ + (B x)_d)`, whose fixed points with `x ≥ 0` are those of `f`.
private noncomputable def fixMap (x : ι → ℝ) : ι → ℝ := fun d =>
  (P.infectionMatrix *ᵥ x) d / (P.δ + (P.infectionMatrix *ᵥ x) d)

omit [DecidableEq ι] in
private theorem Hyps.fixMap_nonneg (h : Hyps P) {x : ι → ℝ} (hx : 0 ≤ x) : 0 ≤ P.fixMap x :=
  fun d => div_nonneg (h.mulVec_nonneg hx d) (by linarith [h.mulVec_nonneg hx d, h.δ_pos])

omit [DecidableEq ι] in
private theorem Hyps.fixMap_lt_one (h : Hyps P) {x : ι → ℝ} (hx : 0 ≤ x) (d : ι) :
    P.fixMap x d < 1 :=
  (div_lt_one (by linarith [h.mulVec_nonneg hx d, h.δ_pos])).2 (by linarith [h.δ_pos])

omit [DecidableEq ι] in
private theorem Hyps.fixMap_mono (h : Hyps P) {x y : ι → ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    P.fixMap x ≤ P.fixMap y := by
  intro d
  have hBx := h.mulVec_nonneg hx d
  have hBxy := h.mulVec_mono hxy d
  have hδ := h.δ_pos
  simp only [fixMap]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

omit [DecidableEq ι] in
private theorem Hyps.continuousAt_fixMap (h : Hyps P) {x : ι → ℝ} (hx : 0 ≤ x) :
    ContinuousAt P.fixMap x := by
  refine continuousAt_pi.2 fun d => ?_
  have hB : Continuous fun y : ι → ℝ => (P.infectionMatrix *ᵥ y) d :=
    (continuous_apply d).comp (continuous_const.matrix_mulVec continuous_id)
  exact hB.continuousAt.div (continuous_const.add hB).continuousAt
    (by linarith [h.mulVec_nonneg hx d, h.δ_pos])

omit [DecidableEq ι] in
private theorem Hyps.dbmfMap_eq_self_iff (h : Hyps P) {x : ι → ℝ} (hx : 0 ≤ x) :
    P.dbmfMap x = x ↔ P.fixMap x = x := by
  have hden : ∀ d, 0 < P.δ + (P.infectionMatrix *ᵥ x) d := fun d => by
    linarith [h.mulVec_nonneg hx d, h.δ_pos]
  constructor
  · intro hf
    funext d
    have := congrFun hf d
    simp only [dbmfMap] at this
    simp only [fixMap]
    rw [div_eq_iff (hden d).ne']
    linarith
  · intro hg
    funext d
    have := congrFun hg d
    simp only [fixMap] at this
    rw [div_eq_iff (hden d).ne'] at this
    simp only [dbmfMap]
    linarith

-- Above the threshold, `g` has a fixed point in `(0, 1)^ι`: the increasing limit of the
-- iterates of `g` from `ε v`, for a positive Perron vector `v` and small `ε > 0`.
private theorem Hyps.exists_endemic (h : Hyps P) {p : ι} (hp : 1 ≤ P.deg p)
    (hρ : 1 < spectralRadius ℂ (P.thresholdMatrix.map (algebraMap ℝ ℂ))) :
    ∃ xs : ι → ℝ, (∀ d, 0 < xs d ∧ xs d < 1) ∧ P.dbmfMap xs = xs := by
  have : Nonempty ι := ⟨p⟩
  obtain ⟨r, v, hr, hv, hFv⟩ := h.exists_right_perron hp hρ
  have hδ := h.δ_pos
  have hBv : ∀ d, (P.infectionMatrix *ᵥ v) d = (r - 1 + P.δ) * v d := fun d => by
    have := congrFun hFv d
    rw [thresholdMatrix_mulVec] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  set a := r - 1 + P.δ with ha_def
  have ha : P.δ < a := by linarith
  have hM : 0 < ∑ d, v d := Finset.sum_pos (fun d _ => hv d) Finset.univ_nonempty
  have hvM : ∀ d, v d ≤ ∑ d, v d := fun d =>
    Finset.single_le_sum (f := v) (fun d _ => (hv d).le) (Finset.mem_univ d)
  set ε := (a - P.δ) / (a * ∑ d, v d) with hε_def
  have hε : 0 < ε := div_pos (by linarith) (mul_pos (by linarith) hM)
  have hεv : ∀ d, a * (ε * v d) ≤ a - P.δ := fun d => by
    have : a * (ε * (∑ d, v d)) = a - P.δ := by
      have : a ≠ 0 := by linarith
      rw [hε_def]; field_simp
    nlinarith [hvM d, mul_pos (by linarith : (0 : ℝ) < a) hε]
  have hy0 : (0 : ι → ℝ) ≤ ε • v := fun d => by
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul]; exact (mul_pos hε (hv d)).le
  have hsub : ε • v ≤ P.fixMap (ε • v) := by
    intro d
    have hB : (P.infectionMatrix *ᵥ (ε • v)) d = a * (ε * v d) := by
      rw [mulVec_smul, Pi.smul_apply, hBv, smul_eq_mul]; ring
    simp only [fixMap, hB, Pi.smul_apply, smul_eq_mul]
    have hpos : 0 < ε * v d := mul_pos hε (hv d)
    rw [le_div_iff₀ (by nlinarith)]
    nlinarith [hεv d]
  set u : ℕ → ι → ℝ := fun k => P.fixMap^[k] (ε • v) with hu_def
  have hu_succ : ∀ k, u (k + 1) = P.fixMap (u k) := fun k =>
    Function.iterate_succ_apply' _ _ _
  have hu_nonneg : ∀ k, 0 ≤ u k := by
    intro k
    induction k with
    | zero => exact hy0
    | succ k ih => rw [hu_succ]; exact h.fixMap_nonneg ih
  have hmono : Monotone u := by
    refine monotone_nat_of_le_succ fun k => ?_
    induction k with
    | zero => rw [hu_succ]; exact hsub
    | succ k ih =>
      calc u (k + 1) = P.fixMap (u k) := hu_succ k
        _ ≤ P.fixMap (u (k + 1)) := h.fixMap_mono (hu_nonneg k) ih
        _ = u (k + 1 + 1) := (hu_succ (k + 1)).symm
  have hbdd : BddAbove (Set.range u) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    cases k with
    | zero =>
      intro d
      have := hεv d
      simp only [hu_def, Function.iterate_zero, id, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
      nlinarith
    | succ k =>
      rw [hu_succ]
      exact fun d => (h.fixMap_lt_one (hu_nonneg k) d).le
  have hlim := tendsto_atTop_ciSup hmono hbdd
  have hxs0 : ε • v ≤ ⨆ k, u k := le_ciSup hbdd 0
  have hxs_nonneg : 0 ≤ ⨆ k, u k := hy0.trans hxs0
  have hfix : P.fixMap (⨆ k, u k) = ⨆ k, u k :=
    isFixedPt_of_tendsto_iterate hlim (h.continuousAt_fixMap hxs_nonneg)
  refine ⟨⨆ k, u k, fun d => ⟨?_, ?_⟩, (h.dbmfMap_eq_self_iff hxs_nonneg).2 hfix⟩
  · exact (mul_pos hε (hv d)).trans_le (hxs0 d)
  · rw [← hfix]
    exact h.fixMap_lt_one hxs_nonneg d

omit [DecidableEq ι] in
-- A nonzero fixed point of `f` in the box is positive, and so is `B` applied to it.
private theorem Hyps.pos_of_fixed (h : Hyps P) {p : ι} (hp : 1 ≤ P.deg p) {z : ι → ℝ}
    (hz : z ∈ Icc (0 : ι → ℝ) 1) (hfz : P.dbmfMap z = z) (hz0 : z ≠ 0) :
    (∀ d, 0 < z d) ∧ ∀ d, 0 < (P.infectionMatrix *ᵥ z) d := by
  have hfe : ∀ d, P.δ * z d = (1 - z d) * (P.infectionMatrix *ᵥ z) d := fun d => by
    have := congrFun hfz d
    simp only [dbmfMap] at this
    linarith
  have hq : ∃ q, 1 ≤ P.deg q ∧ 0 < z q := by
    obtain ⟨t, ht⟩ := exists_pos_of_ne_zero hz.1 hz0
    by_cases htd : 1 ≤ P.deg t
    · exact ⟨t, htd, ht⟩
    · refine ⟨p, hp, lt_of_le_of_ne (hz.1 p) fun hzp => ?_⟩
      have := hfe p
      rw [← hzp] at this
      linarith [h.mulVec_pos hz.1 (Or.inl hp) ht]
  obtain ⟨q, hq, hzq⟩ := hq
  have hB : ∀ d, 0 < (P.infectionMatrix *ᵥ z) d := fun d => h.mulVec_pos hz.1 (Or.inr hq) hzq
  refine ⟨fun d => lt_of_le_of_ne (hz.1 d) fun hzd => ?_, hB⟩
  have := hfe d
  rw [← hzd] at this
  linarith [hB d]

omit [DecidableEq ι] in
-- `g` is strictly subhomogeneous, so of two positive fixed points each lies above the other.
private theorem Hyps.le_of_fixMap (h : Hyps P) [Nonempty ι] {z z' : ι → ℝ}
    (hz : ∀ d, 0 < z d) (hz' : ∀ d, 0 < z' d) (hgz : P.fixMap z = z)
    (hgz' : P.fixMap z' = z') (hBz' : ∀ d, 0 < (P.infectionMatrix *ᵥ z') d) : z' ≤ z := by
  obtain ⟨d0, hd0⟩ := Finite.exists_min fun d => z d / z' d
  set c := z d0 / z' d0 with hc_def
  have hc : 0 < c := div_pos (hz d0) (hz' d0)
  have hcz : c • z' ≤ z := fun d => by
    have : c ≤ z d / z' d := hd0 d
    rw [le_div_iff₀ (hz' d)] at this
    simpa [smul_eq_mul] using this
  have hcd0 : c * z' d0 = z d0 := by rw [hc_def]; field_simp [(hz' d0).ne']
  by_cases hc1 : 1 ≤ c
  · intro d
    have := hcz d
    simp only [Pi.smul_apply, smul_eq_mul] at this
    nlinarith [hz' d]
  · push Not at hc1
    exfalso
    have hmono := h.fixMap_mono (fun d => by
      simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul]; exact (mul_pos hc (hz' d)).le) hcz d0
    rw [hgz] at hmono
    set s := (P.infectionMatrix *ᵥ z') d0 with hs_def
    have hs : 0 < s := hBz' d0
    have hδ := h.δ_pos
    have hz'd0 : z' d0 = s / (P.δ + s) := by
      have := congrFun hgz' d0
      simp only [fixMap] at this
      rw [← hs_def] at this
      exact this.symm
    have hg : P.fixMap (c • z') d0 = c * s / (P.δ + c * s) := by
      simp only [fixMap, mulVec_smul, Pi.smul_apply, smul_eq_mul, hs_def]
    have hlt : c * z' d0 < P.fixMap (c • z') d0 := by
      rw [hg, hz'd0, mul_div_assoc']
      exact div_lt_div_of_pos_left (mul_pos hc hs) (by positivity) (by nlinarith)
    linarith

-- Above the threshold: exactly two equilibria in the box, `0` and a positive `xs`.
private theorem Hyps.above (h : Hyps P) {p : ι} (hp : 1 ≤ P.deg p)
    (hρ : 1 < spectralRadius ℂ (P.thresholdMatrix.map (algebraMap ℝ ℂ))) :
    ∃ xs : ι → ℝ, (∀ d, 0 < xs d ∧ xs d < 1) ∧
      ∀ x ∈ Icc (0 : ι → ℝ) 1, P.dbmfMap x = x ↔ x = 0 ∨ x = xs := by
  have : Nonempty ι := ⟨p⟩
  obtain ⟨xs, hxs, hfxs⟩ := h.exists_endemic hp hρ
  have hxs0 : 0 ≤ xs := fun d => (hxs d).1.le
  have hxs_box : xs ∈ Icc (0 : ι → ℝ) 1 := ⟨hxs0, fun d => (hxs d).2.le⟩
  have hxs_ne : xs ≠ 0 := fun h0 => (hxs p).1.ne' (by rw [h0]; rfl)
  refine ⟨xs, hxs, fun x hx => ⟨fun hfx => ?_, ?_⟩⟩
  · by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      obtain ⟨hxpos, hBx⟩ := h.pos_of_fixed hp hx hfx hx0
      obtain ⟨-, hBxs⟩ := h.pos_of_fixed hp hxs_box hfxs hxs_ne
      have hgx := (h.dbmfMap_eq_self_iff hx.1).1 hfx
      have hgxs := (h.dbmfMap_eq_self_iff hxs0).1 hfxs
      exact le_antisymm (h.le_of_fixMap (fun d => (hxs d).1) hxpos hgxs hgx hBx)
        (h.le_of_fixMap hxpos (fun d => (hxs d).1) hgx hgxs hBxs)
  · rintro (rfl | rfl)
    · exact dbmfMap_zero
    · exact hfxs

/-! ### Above the threshold: monotonicity and global attraction -/

omit [DecidableEq ι] in
-- Under `δ + β n (d_avg + d_max) / (n - 1) ≤ 1`, `f` is monotone on the box.
private theorem Hyps.monotone_on_box (h : Hyps P)
    (hE : P.δ + P.β * P.n * (P.avgDegree + P.maxDegree) / (P.n - 1) ≤ 1) {x y : ι → ℝ}
    (hx : x ∈ Icc (0 : ι → ℝ) 1) (hy : y ∈ Icc (0 : ι → ℝ) 1) (hxy : x ≤ y) :
    P.dbmfMap x ≤ P.dbmfMap y := by
  intro d
  have hBx : (P.infectionMatrix *ᵥ x) d ≤ 1 - P.δ := by
    linarith [h.mulVec_le hx d, h.sum_infectionMatrix_le d]
  have hBxy := h.mulVec_mono hxy d
  have h1 := mul_nonneg (sub_nonneg.2 (hxy d)) (sub_nonneg.2 hBx)
  have h2 := mul_nonneg (sub_nonneg.2 (hy.2 d)) (sub_nonneg.2 hBxy)
  simp only [dbmfMap]
  simp only [Pi.one_apply] at h2
  nlinarith

omit [DecidableEq ι] in
private theorem Hyps.iterate_mono (h : Hyps P)
    (hE : P.δ + P.β * P.n * (P.avgDegree + P.maxDegree) / (P.n - 1) ≤ 1) {x y : ι → ℝ}
    (hx : x ∈ Icc (0 : ι → ℝ) 1) (hy : y ∈ Icc (0 : ι → ℝ) 1) (hxy : x ≤ y) (k : ℕ) :
    P.dbmfMap^[k] x ≤ P.dbmfMap^[k] y := by
  induction k with
  | zero => exact hxy
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h.monotone_on_box hE (h.mapsTo.iterate k hx) (h.mapsTo.iterate k hy) ih

omit [DecidableEq ι] in
-- `f(c x) ≥ c f(x)` for `0 ≤ c ≤ 1` and `x` in the box.
private theorem Hyps.smul_le_dbmfMap_smul (h : Hyps P) {x : ι → ℝ} (hx : x ∈ Icc (0 : ι → ℝ) 1)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : c • P.dbmfMap x ≤ P.dbmfMap (c • x) := by
  intro d
  have hB := h.mulVec_nonneg hx.1 d
  have key := mul_nonneg (mul_nonneg (mul_nonneg hc0 hB) (hx.1 d)) (sub_nonneg.2 hc1)
  simp only [dbmfMap, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  nlinarith

omit [DecidableEq ι] in
-- `f((1 + s) xs) ≤ (1 + s) xs` at an equilibrium `xs ≥ 0`, for `s ≥ 0`.
private theorem Hyps.dbmfMap_smul_le (h : Hyps P) {xs : ι → ℝ} (hxs : 0 ≤ xs)
    (hfxs : P.dbmfMap xs = xs) {s : ℝ} (hs : 0 ≤ s) :
    P.dbmfMap ((1 + s) • xs) ≤ (1 + s) • xs := by
  intro d
  have hfe := congrFun hfxs d
  have hB := h.mulVec_nonneg hxs d
  simp only [dbmfMap] at hfe
  have key := mul_nonneg (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + s) hs) (hxs d)) hB
  simp only [dbmfMap, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  nlinarith

omit [DecidableEq ι] in
-- Two steps of `f` make every nonzero state of the box positive.
private theorem Hyps.pos_iterate_two (h : Hyps P)
    (hE : P.δ + P.β * P.n * (P.avgDegree + P.maxDegree) / (P.n - 1) ≤ 1) {p : ι}
    (hp : 1 ≤ P.deg p) {y : ι → ℝ} (hy : y ∈ Icc (0 : ι → ℝ) 1) (hy0 : y ≠ 0) (d : ι) :
    0 < P.dbmfMap (P.dbmfMap y) d := by
  have hδ1 : P.δ < 1 := by
    have h1 := h.sum_infectionMatrix_le p
    have h2 : 0 < ∑ t, P.infectionMatrix p t :=
      (h.infectionMatrix_pos (Or.inl hp)).trans_le (Finset.single_le_sum
        (f := fun t => P.infectionMatrix p t) (fun t _ => h.infectionMatrix_nonneg p t)
        (Finset.mem_univ p))
    linarith
  -- a state of the box with a positive class of positive degree is mapped to a positive state
  have step : ∀ z ∈ Icc (0 : ι → ℝ) 1, ∀ q, 1 ≤ P.deg q → 0 < z q → ∀ d, 0 < P.dbmfMap z d := by
    intro z hz q hq hzq d
    have hBz : 0 < (P.infectionMatrix *ᵥ z) d := h.mulVec_pos hz.1 (Or.inr hq) hzq
    have hz0 := hz.1 d
    have hz1 := hz.2 d
    simp only [Pi.zero_apply, Pi.one_apply] at hz0 hz1
    simp only [dbmfMap]
    rcases hz0.lt_or_eq with hzd | hzd
    · nlinarith [mul_nonneg (sub_nonneg.2 hz1) hBz.le]
    · rw [← hzd]
      linarith
  have hfy := h.mapsTo hy
  apply step _ hfy p hp
  by_cases hq : ∃ q, 1 ≤ P.deg q ∧ 0 < y q
  · obtain ⟨q, hq, hyq⟩ := hq
    exact step y hy q hq hyq p
  · push Not at hq
    obtain ⟨t, ht⟩ := exists_pos_of_ne_zero hy.1 hy0
    have hyp : y p = 0 := le_antisymm (hq p hp) (hy.1 p)
    simp only [dbmfMap, hyp, mul_zero, sub_zero, one_mul, zero_add]
    exact h.mulVec_pos hy.1 (Or.inl hp) ht

omit [DecidableEq ι] in
private theorem Hyps.monotone_iterate (h : Hyps P)
    (hE : P.δ + P.β * P.n * (P.avgDegree + P.maxDegree) / (P.n - 1) ≤ 1) {z : ι → ℝ}
    (hz : z ∈ Icc (0 : ι → ℝ) 1) (hzf : z ≤ P.dbmfMap z) : Monotone fun j => P.dbmfMap^[j] z :=
  monotone_nat_of_le_succ fun j => by
    simp only [Function.iterate_succ_apply]
    exact h.iterate_mono hE hz (h.mapsTo hz) hzf j

omit [DecidableEq ι] in
private theorem Hyps.antitone_iterate (h : Hyps P)
    (hE : P.δ + P.β * P.n * (P.avgDegree + P.maxDegree) / (P.n - 1) ≤ 1) {z : ι → ℝ}
    (hz : z ∈ Icc (0 : ι → ℝ) 1) (hfz : P.dbmfMap z ≤ z) : Antitone fun j => P.dbmfMap^[j] z :=
  antitone_nat_of_succ_le fun j => by
    simp only [Function.iterate_succ_apply]
    exact h.iterate_mono hE (h.mapsTo hz) hz hfz j

omit [DecidableEq ι] in
-- Under the extra condition, the endemic equilibrium attracts every nonzero orbit of the box:
-- after two steps the orbit lies between the iterates of `c xs` and of `1`, which converge
-- monotonically to equilibria other than `0`, hence to `xs`.
private theorem Hyps.tendsto_endemic (h : Hyps P)
    (hE : P.δ + P.β * P.n * (P.avgDegree + P.maxDegree) / (P.n - 1) ≤ 1) {p : ι}
    (hp : 1 ≤ P.deg p) {xs : ι → ℝ} (hxs : ∀ d, 0 < xs d ∧ xs d < 1)
    (hfix : ∀ x ∈ Icc (0 : ι → ℝ) 1, P.dbmfMap x = x ↔ x = 0 ∨ x = xs)
    {y : ι → ℝ} (hy : y ∈ Icc (0 : ι → ℝ) 1) (hy0 : y ≠ 0) :
    Tendsto (fun k => P.dbmfMap^[k] y) atTop (𝓝 xs) := by
  have : Nonempty ι := ⟨p⟩
  have hxs_box : xs ∈ Icc (0 : ι → ℝ) 1 := ⟨fun d => (hxs d).1.le, fun d => (hxs d).2.le⟩
  have hfxs : P.dbmfMap xs = xs := (hfix xs hxs_box).2 (Or.inr rfl)
  have hy2 : P.dbmfMap (P.dbmfMap y) ∈ Icc (0 : ι → ℝ) 1 := h.mapsTo (h.mapsTo hy)
  have hy2pos := h.pos_iterate_two hE hp hy hy0
  obtain ⟨d0, hd0⟩ := Finite.exists_min fun d => P.dbmfMap (P.dbmfMap y) d / xs d
  set c := min 1 (P.dbmfMap (P.dbmfMap y) d0 / xs d0) with hc_def
  have hc0 : 0 < c := lt_min one_pos (div_pos (hy2pos d0) (hxs d0).1)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcxs : c • xs ≤ P.dbmfMap (P.dbmfMap y) := fun d => by
    have : c ≤ P.dbmfMap (P.dbmfMap y) d / xs d := (min_le_right _ _).trans (hd0 d)
    rw [le_div_iff₀ (hxs d).1] at this
    simpa [smul_eq_mul, mul_comm] using this
  have hcxs_le : c • xs ≤ xs := fun d => by
    simp only [Pi.smul_apply, smul_eq_mul]
    nlinarith [(hxs d).1]
  have hlo_box : c • xs ∈ Icc (0 : ι → ℝ) 1 :=
    ⟨fun d => by simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [(hxs d).1],
      hcxs_le.trans hxs_box.2⟩
  have hone_box : (1 : ι → ℝ) ∈ Icc (0 : ι → ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the lower iterates increase to `xs`
  have hL0 : c • xs ≤ P.dbmfMap (c • xs) := by
    simpa [hfxs] using h.smul_le_dbmfMap_smul hxs_box hc0.le hc1
  have hLmono := h.monotone_iterate hE hlo_box hL0
  have hLle : ∀ k, P.dbmfMap^[k] (c • xs) ≤ xs := fun k => by
    simpa [Function.iterate_fixed hfxs] using h.iterate_mono hE hlo_box hxs_box hcxs_le k
  have hLbdd : BddAbove (Set.range fun k => P.dbmfMap^[k] (c • xs)) :=
    ⟨xs, by rintro _ ⟨k, rfl⟩; exact hLle k⟩
  have hLlim := tendsto_atTop_ciSup hLmono hLbdd
  have hℓ_lo : c • xs ≤ ⨆ k, P.dbmfMap^[k] (c • xs) := le_ciSup hLbdd 0
  have hℓ_box : (⨆ k, P.dbmfMap^[k] (c • xs)) ∈ Icc (0 : ι → ℝ) 1 :=
    ⟨hlo_box.1.trans hℓ_lo, (ciSup_le hLle).trans hxs_box.2⟩
  have hℓ : (⨆ k, P.dbmfMap^[k] (c • xs)) = xs := by
    rcases (hfix _ hℓ_box).1
      (isFixedPt_of_tendsto_iterate hLlim continuous_dbmfMap.continuousAt) with h0 | h1
    · exfalso
      have := hℓ_lo p
      rw [h0] at this
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      nlinarith [(hxs p).1]
    · exact h1
  -- the upper iterates decrease to `xs`
  have hU0 : P.dbmfMap 1 ≤ 1 := fun d => by
    simp only [dbmfMap, Pi.one_apply, sub_self, zero_mul, add_zero, mul_one]
    linarith [h.δ_pos]
  have hUanti := h.antitone_iterate hE hone_box hU0
  have hUge : ∀ k, xs ≤ P.dbmfMap^[k] 1 := fun k => by
    simpa [Function.iterate_fixed hfxs] using h.iterate_mono hE hxs_box hone_box hxs_box.2 k
  have hUbdd : BddBelow (Set.range fun k => P.dbmfMap^[k] (1 : ι → ℝ)) :=
    ⟨xs, by rintro _ ⟨k, rfl⟩; exact hUge k⟩
  have hUlim := tendsto_atTop_ciInf hUanti hUbdd
  have hυ_lo : xs ≤ ⨅ k, P.dbmfMap^[k] (1 : ι → ℝ) := le_ciInf hUge
  have hυ_box : (⨅ k, P.dbmfMap^[k] (1 : ι → ℝ)) ∈ Icc (0 : ι → ℝ) 1 :=
    ⟨hxs_box.1.trans hυ_lo, ciInf_le hUbdd 0⟩
  have hυ : (⨅ k, P.dbmfMap^[k] (1 : ι → ℝ)) = xs := by
    rcases (hfix _ hυ_box).1
      (isFixedPt_of_tendsto_iterate hUlim continuous_dbmfMap.continuousAt) with h0 | h1
    · exfalso
      have := hυ_lo p
      rw [h0, Pi.zero_apply] at this
      linarith [(hxs p).1, this]
    · exact h1
  rw [hℓ] at hLlim
  rw [hυ] at hUlim
  have hy2lim : Tendsto (fun k => P.dbmfMap^[k] (P.dbmfMap (P.dbmfMap y))) atTop (𝓝 xs) := by
    refine tendsto_pi_nhds.2 fun d => ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (((continuous_apply d).tendsto _).comp hLlim) (((continuous_apply d).tendsto _).comp hUlim)
      (fun k => h.iterate_mono hE hlo_box hy2 hcxs k d)
      (fun k => h.iterate_mono hE hy2 hone_box hy2.2 k d)
  refine (tendsto_add_atTop_iff_nat 2).1 (hy2lim.congr fun k => ?_)
  simp only [Function.iterate_succ_apply]

omit [DecidableEq ι] in
-- Under the extra condition, the endemic equilibrium is Lyapunov stable: the order interval
-- `[(1 - s) xs, (1 + s) xs]` is invariant and contains a ball around `xs`.
private theorem Hyps.stable_endemic (h : Hyps P)
    (hE : P.δ + P.β * P.n * (P.avgDegree + P.maxDegree) / (P.n - 1) ≤ 1) [Nonempty ι]
    {xs : ι → ℝ} (hxs : ∀ d, 0 < xs d ∧ xs d < 1) (hfxs : P.dbmfMap xs = xs) :
    ∀ ε > 0, ∃ η > 0, ∀ x : ι → ℝ, ‖x - xs‖ < η → ∀ k, ‖P.dbmfMap^[k] x - xs‖ < ε := by
  intro ε hε
  have hxs_box : xs ∈ Icc (0 : ι → ℝ) 1 := ⟨fun d => (hxs d).1.le, fun d => (hxs d).2.le⟩
  obtain ⟨d0, hd0⟩ := Finite.exists_min xs
  obtain ⟨d1, hd1⟩ := Finite.exists_max xs
  have hmn := (hxs d0).1
  have hmx := (hxs d1).2
  have hmx0 := (hxs d1).1
  set s := min (ε / 2) (min (1 / 2) ((1 - xs d1) / xs d1)) with hs_def
  have hs : 0 < s := lt_min (half_pos hε) (lt_min (by norm_num) (div_pos (by linarith) hmx0))
  have hs1 : s ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hsε : s < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hsup : s * xs d1 ≤ 1 - xs d1 := by
    have : s ≤ (1 - xs d1) / xs d1 := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ hmx0] at this
  refine ⟨s * xs d0, mul_pos hs hmn, fun x hx k => ?_⟩
  have hxd : ∀ d, |x d - xs d| < s * xs d0 := fun d => by
    have := (norm_le_pi_norm (x - xs) d).trans_lt hx
    simpa [Real.norm_eq_abs] using this
  have hlo : (1 - s) • xs ≤ x := fun d => by
    have := abs_lt.1 (hxd d)
    simp only [Pi.smul_apply, smul_eq_mul]
    nlinarith [hd0 d]
  have hhi : x ≤ (1 + s) • xs := fun d => by
    have := abs_lt.1 (hxd d)
    simp only [Pi.smul_apply, smul_eq_mul]
    nlinarith [hd0 d]
  have hlo_box : (1 - s) • xs ∈ Icc (0 : ι → ℝ) 1 :=
    ⟨fun d => by
      simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [(hxs d).1],
     fun d => by
      simp only [Pi.one_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [(hxs d).1, (hxs d).2]⟩
  have hhi_box : (1 + s) • xs ∈ Icc (0 : ι → ℝ) 1 :=
    ⟨fun d => by
      simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [(hxs d).1],
     fun d => by
      simp only [Pi.one_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hd1 d, (hxs d).1]⟩
  have hx_box : x ∈ Icc (0 : ι → ℝ) 1 := ⟨hlo_box.1.trans hlo, hhi.trans hhi_box.2⟩
  have hsub : (1 - s) • xs ≤ P.dbmfMap ((1 - s) • xs) := by
    simpa [hfxs] using h.smul_le_dbmfMap_smul hxs_box (by linarith) (by linarith)
  have hsuper := h.dbmfMap_smul_le hxs_box.1 hfxs hs.le
  have a1 := (h.monotone_iterate hE hlo_box hsub (Nat.zero_le k)).trans
    (h.iterate_mono hE hlo_box hx_box hlo k)
  have a2 := (h.iterate_mono hE hx_box hhi_box hhi k).trans
    (h.antitone_iterate hE hhi_box hsuper (Nat.zero_le k))
  rw [pi_norm_lt_iff hε]
  intro d
  have b1 := a1 d
  have b2 := a2 d
  simp only [Function.iterate_zero, id, Pi.smul_apply, smul_eq_mul] at b1 b2
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt]
  constructor <;> nlinarith [(hxs d).1, (hxs d).2]

end Parameters

open Parameters

/-- **Threshold theorem for the activity-driven SIS DBMF map.** TODO -/
theorem dbmf_threshold {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Parameters ι)
    (hδ : 0 < P.δ) (hδ1 : P.δ ≤ 1) (hβ : 0 < P.β)
    (hπS : ∀ d, 0 < P.πS d ∧ P.πS d ≤ 1) (hπX : ∀ d, 0 < P.πX d ∧ P.πX d ≤ 1)
    (hm : ∀ d, 0 < P.m d) (hm1 : ∑ d, P.m d = 1) (hdeg : ∀ d, P.deg d < P.n)
    (hrow : P.β * P.n * (P.avgDegree + P.maxDegree) / (P.n - 1) ≤ 1) :
    MapsTo P.dbmfMap (Icc 0 1) (Icc 0 1) ∧
    (spectralRadius ℂ (P.thresholdMatrix.map (algebraMap ℝ ℂ)) ≤ 1 →
      (∀ x ∈ Icc (0 : ι → ℝ) 1, P.dbmfMap x = x ↔ x = 0) ∧
      (∀ ε > 0, ∃ η > 0, ∀ x ∈ Icc (0 : ι → ℝ) 1, ‖x‖ < η → ∀ k, ‖P.dbmfMap^[k] x‖ < ε) ∧
      ∀ x ∈ Icc (0 : ι → ℝ) 1, Tendsto (fun k => P.dbmfMap^[k] x) atTop (𝓝 0)) ∧
    (1 < spectralRadius ℂ (P.thresholdMatrix.map (algebraMap ℝ ℂ)) →
      ∃ xs : ι → ℝ, (∀ d, 0 < xs d ∧ xs d < 1) ∧
        (∀ x ∈ Icc (0 : ι → ℝ) 1, P.dbmfMap x = x ↔ x = 0 ∨ x = xs) ∧
        (P.δ + P.β * P.n * (P.avgDegree + P.maxDegree) / (P.n - 1) ≤ 1 →
          (∀ ε > 0, ∃ η > 0, ∀ x : ι → ℝ, ‖x - xs‖ < η → ∀ k, ‖P.dbmfMap^[k] x - xs‖ < ε) ∧
          ∀ x ∈ Icc (0 : ι → ℝ) 1, x ≠ 0 → Tendsto (fun k => P.dbmfMap^[k] x) atTop (𝓝 xs))) := by
  have h : Hyps P := ⟨hδ, hδ1, hβ, fun d => (hπS d).1, fun d => (hπS d).2, fun d => (hπX d).1,
    fun d => (hπX d).2, hm, hm1, hdeg, hrow⟩
  have : Nonempty ι := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    simp at hm1
  refine ⟨h.mapsTo, h.below, fun hρ => ?_⟩
  obtain ⟨p, hp⟩ : ∃ p, 1 ≤ P.deg p := by
    by_contra hc
    push Not at hc
    exact (h.spectralRadius_le_one_of_forall fun d => by have := hc d; omega).not_gt hρ
  obtain ⟨xs, hxs, hfix⟩ := h.above hp hρ
  have hxs_box : xs ∈ Icc (0 : ι → ℝ) 1 := ⟨fun d => (hxs d).1.le, fun d => (hxs d).2.le⟩
  exact ⟨xs, hxs, hfix, fun hE => ⟨h.stable_endemic hE hxs ((hfix xs hxs_box).2 (Or.inr rfl)),
    fun x hx hx0 => h.tendsto_endemic hE hp hxs hfix hx hx0⟩⟩

end Domains.Biology.Epidemiology.ActivityDrivenSIS
