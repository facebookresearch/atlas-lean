/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusMonotone
public import Mathlib.Analysis.Convex.Function
import MathlibExt.LinearAlgebra.Matrix.BlockAntiDiagonal
import MathlibExt.LinearAlgebra.Matrix.PositivePerron
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Levinger's monotonicity theorem

Balancing by the two positive Perron vectors produces edge weights with equal incoming and
outgoing sums. The logarithm inequality then supplies a common lower bound for a matrix
and its transpose. Positive perturbations and Gelfand's formula remove irreducibility.
-/

public section

namespace Matrix
namespace Levinger

open Finset Filter Set
open scoped Topology NNReal ENNReal Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι]

private noncomputable abbrev rad (A : Matrix ι ι ℝ) := spectralRadius ℂ (A.map (algebraMap ℝ ℂ))
private abbrev mix (A : Matrix ι ι ℝ) (s : ℝ) := (1 - s) • A + s • Aᵀ

private lemma reflect (A : Matrix ι ι ℝ) (s : ℝ) : rad (mix A (1 - s)) = rad (mix A s) := by
  classical
  have h : mix A (1 - s) = (mix A s)ᵀ := by
    ext i j; simp [mix, Matrix.add_apply, Matrix.smul_apply, transpose_apply]; ring
  rw [h]; exact spectralRadius_transpose ((mix A s).map (algebraMap ℝ ℂ))

private lemma positive_pair [Nonempty ι] (A : Matrix ι ι ℝ) (pos : ∀ i j, 0 < A i j) :
    ∃ r : ℝ, ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ A *ᵥ v = r • v ∧ rad A = ENNReal.ofReal r ∧ 0 < r := by
  classical
  obtain ⟨r, v, hr, hv, eig, bound⟩ :=
    (MetaMathlibExt.Matrix.isIrreducible_of_pos pos).perron_frobenius
  exact ⟨r, v, hv, eig, spectralRadius_eq_of_perron (fun i j ↦ (pos _ _).le) hr hv eig bound, hr⟩

-- Apply log(q) ≤ q−1 to ratios q = y_j/y_i. The log terms disappear against a
-- nonnegative flow whose two marginals agree.
private lemma flow_bound (F : ι → ι → ℝ) (nn : ∀ i j, 0 ≤ F i j)
    (bal : ∀ i, ∑ j, F i j = ∑ j, F j i) (y : ι → ℝ) (hy : ∀ i, 0 < y i) :
    (∑ i, ∑ j, F i j) ≤ ∑ i, ∑ j, F i j * (y j / y i) := by
  have step (i j) : F i j * (Real.log (y j) - Real.log (y i)) ≤ F i j * (y j / y i - 1) := by
    apply mul_le_mul_of_nonneg_left _ (nn i j)
    rw [← Real.log_div (hy j).ne' (hy i).ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hy j) (hy i))
  have cancel : (∑ i, ∑ j, F i j * Real.log (y j)) = ∑ i, ∑ j, F i j * Real.log (y i) := by
    rw [sum_comm]; simp_rw [← sum_mul, bal]
  have h := sum_le_sum (s := univ) (fun i _ ↦ sum_le_sum (s := univ) (fun j _ ↦ step i j))
  simp_rw [mul_sub, mul_one, sum_sub_distrib] at h; linarith

private lemma balance_test (B : Matrix ι ι ℝ) (nn : ∀ i j, 0 ≤ B i j) {r : ℝ}
    (u v : ι → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (left : u ᵥ* B = r • u) (right : B *ᵥ v = r • v) (x : ι → ℝ) (hx : ∀ i, 0 < x i) :
    r * (∑ i, u i * v i) ≤ ∑ i, u i * v i * ((B *ᵥ x) i / x i) := by
  let F (i j : ι) := u i * (B i j * v j)
  have row (i) : ∑ j, F i j = r * (u i * v i) := by
    dsimp [F]; rw [← mul_sum]; change u i * (B *ᵥ v) i = _; rw [right]; simp; ring
  have col (j) : ∑ i, F i j = r * (u j * v j) := by
    dsimp [F]; simp_rw [← mul_assoc]; rw [← sum_mul]; change (u ᵥ* B) j * v j = _; rw [left]; simp
  let y (i : ι) := x i / v i
  have h := flow_bound F (fun i j ↦ mul_nonneg (hu i).le (mul_nonneg (nn i j) (hv j).le))
    (fun i ↦ (row i).trans (col i).symm) y (fun i ↦ div_pos (hx i) (hv i))
  simp_rw [row, ← mul_sum] at h
  refine h.trans_eq (sum_congr rfl fun i _ ↦ ?_)
  change _ = u i * v i * ((∑ j, B i j * x j) / x i)
  rw [Finset.sum_div, mul_sum]; apply sum_congr rfl; intro j _
  dsimp [F, y]; field_simp [(hx i).ne', (hv i).ne', (hv j).ne']

omit [Fintype ι] in
private lemma mix_pos (A : Matrix ι ι ℝ) (pos : ∀ i j, 0 < A i j) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    ∀ i j, 0 < mix A s i j := by
  intro i j; change 0 < (1 - s) * A i j + s * A j i
  rcases hs.1.eq_or_lt with h | h
  · rw [← h]; simpa using pos i j
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) (pos i j).le)
      (mul_pos h (pos j i))

private lemma towards_transpose [Nonempty ι] (B : Matrix ι ι ℝ) (pos : ∀ i j, 0 < B i j)
    {a : ℝ} (ha : a ∈ Set.Icc 0 1) : rad B ≤ rad (mix B a) := by
  obtain ⟨r, v, hv, right, rb, hr⟩ := positive_pair B pos
  obtain ⟨l, u, hu, left, lb, hl⟩ := positive_pair Bᵀ (fun i j ↦ pos j i)
  have tr : rad Bᵀ = rad B := spectralRadius_transpose _
  have eq : l = r := by
    rw [tr, rb] at lb
    simpa only [ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal hl.le] using
      congrArg ENNReal.toReal lb.symm
  subst l; rw [mulVec_transpose] at left
  obtain ⟨q, x, hx, eig, rq, _⟩ := positive_pair (mix B a) (mix_pos B pos ha)
  have h₁ := balance_test B (fun i j ↦ (pos i j).le) u v hu hv left right x hx
  have h₂ := balance_test Bᵀ (fun i j ↦ (pos j i).le) v u hv hu
    (by rw [vecMul_transpose, right]) (by rw [mulVec_transpose, left]) x hx
  let p (i : ι) := u i * v i
  have pp : 0 < ∑ i, p i := sum_pos (fun i _ ↦ mul_pos (hu i) (hv i)) univ_nonempty
  have h₂' : r * (∑ i, p i) ≤ ∑ i, p i * ((Bᵀ *ᵥ x) i / x i) := by
    simpa only [p, mul_comm (v _) (u _)] using h₂
  have identity : (1 - a) * (∑ i, p i * ((B *ᵥ x) i / x i)) +
      a * (∑ i, p i * ((Bᵀ *ᵥ x) i / x i)) = q * ∑ i, p i := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]; apply sum_congr rfl; intro i _
    have e := congrFun eig i
    simp only [mix, add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
    field_simp [(hx i).ne']; linear_combination p i * e
  change r * (∑ i, p i) ≤ _ at h₁
  have le := add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ha.2))
    (mul_le_mul_of_nonneg_left h₂' ha.1)
  rw [identity] at le
  have h : r ≤ q :=
    le_of_mul_le_mul_right (by linarith only [le] : r * (∑ i, p i) ≤ q * ∑ i, p i) pp
  rw [rb, rq]; exact ENNReal.ofReal_le_ofReal h

private lemma positive_mono [Nonempty ι] (A : Matrix ι ι ℝ) (pos : ∀ i j, 0 < A i j)
    {s t : ℝ} (hs : s ∈ Set.Icc 0 (1 / 2)) (ht : t ∈ Set.Icc 0 (1 / 2)) (hst : s ≤ t) :
    rad (mix A s) ≤ rad (mix A t) := by
  rcases hst.eq_or_lt with rfl | lt
  · exact le_rfl
  have den : 0 < 1 - 2 * s := by linarith [ht.2]
  let a := (t - s) / (1 - 2 * s)
  have h : a ∈ Set.Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr hst) den.le,
    (div_le_one den).mpr (by linarith [ht.2, hs.2])⟩
  have f : mix (mix A s) a = mix A t := by
    have eq : a * (1 - 2 * s) = t - s := div_mul_cancel₀ _ den.ne'
    ext i j; dsimp only [mix, Matrix.add_apply, Matrix.smul_apply, transpose_apply, smul_eq_mul]
    linear_combination (A j i - A i j) * eq
  rw [← f]; exact towards_transpose _ (mix_pos A pos ⟨hs.1, by linarith [hs.2]⟩) h

-- Upper bound in the limit. Gelfand's radius is the limit of power-norm bounds,
-- each continuous in the entries. No irreducibility or simple root is needed here.
private lemma shift_limit (B : Matrix ι ι ℝ) {r : ENNReal}
    (h : ∀ ε > (0 : ℝ), r ≤ rad (B.map (· + ε))) : r ≤ rad B := by
  classical
  let C (ε : ℝ) := (B.map (· + ε)).map (algebraMap ℝ ℂ)
  have c : Continuous C := continuous_matrix fun i j ↦ by
    change Continuous (fun ε : ℝ ↦ ((B i j + ε : ℝ) : ℂ)); fun_prop
  have zero : C 0 = B.map (algebraMap ℝ ℂ) := by ext; simp [C]
  rw [rad, ← zero, spectrum.spectralRadius_eq_gelfandRadius]
  apply ge_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp (tendsto_gelfandRadius' (C 0)))
  intro k
  have cont : Continuous fun ε ↦ ENNReal.ofReal (‖(C ε) ^ (k : ℕ)‖ ^ (k : ℝ)⁻¹) :=
    ENNReal.continuous_ofReal.comp <| (Real.continuous_rpow_const
      (inv_nonneg.mpr (by positivity : 0 ≤ (k : ℝ)))).comp (c.pow _).norm
  apply ge_of_tendsto ((cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  apply (h ε hε).trans
  change spectralRadius ℂ (C ε) ≤ _
  rw [spectrum.spectralRadius_eq_gelfandRadius]
  exact ENNReal.ofReal_le_ofReal (gelfandRadius_le_norm_pow (C ε) k.ne_zero)

end Levinger

open Levinger Set in
/-- **Levinger's spectral radius monotonicity theorem.** For an entrywise nonnegative real
square matrix $A$, let $r(t)=\rho((1-t)A+tA^T)$, using the complex spectral radius. Then
$r$ is nondecreasing on $[0,1 / 2]$ and nonincreasing on $[1 / 2,1]$. No irreducibility or
concavity is assumed.

Source: L. Altenberg and J. E. Cohen, *Nonconcavity of the spectral radius in Levinger's
theorem*, Linear Algebra Appl. 606 (2020), 201–218,
[DOI](https://doi.org/10.1016/j.laa.2020.07.028),
read in [arXiv:2007.02618v4](https://arxiv.org/pdf/2007.02618v4), §1 p. 2, for the
homotopy and the monotonicity statement attributed to Levinger [8] (not read). The statement on
$[1/2,1]$ and the empty case are proved here. -/
theorem monotoneOn_antitoneOn_spectralRadius_transpose_mix {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (nn : ∀ i j, 0 ≤ A i j) :
    let f := fun t : ℝ ↦ spectralRadius ℂ (((1 - t) • A + t • Aᵀ).map (algebraMap ℝ ℂ))
    MonotoneOn f (Set.Icc 0 (1 / 2)) ∧ AntitoneOn f (Set.Icc (1 / 2) 1) := by
  classical
  intro f
  have mono : MonotoneOn f (Set.Icc 0 (1 / 2)) := by
    intro s hs t ht hst
    rcases isEmpty_or_nonempty ι with empty | ne
    · exact le_of_eq (congrArg rad (Subsingleton.elim (mix A s) (mix A t)))
    change rad (mix A s) ≤ rad (mix A t)
    apply shift_limit; intro ε hε
    let P := A.map (· + ε)
    have same (y : ℝ) : mix P y = (mix A y).map (· + ε) := by
      ext i j; dsimp [mix, P]; ring
    rw [← same]
    apply le_trans _ (positive_mono P (fun i j ↦ add_pos_of_nonneg_of_pos (nn _ _) hε) hs ht hst)
    rw [same]; apply (powers_le_and_spectralRadius_le_of_nonneg ?_ ?_).2
    · intro i j; change 0 ≤ (1 - s) * A i j + s * A j i
      exact add_nonneg (mul_nonneg (by linarith [hs.2]) (nn _ _)) (mul_nonneg hs.1 (nn _ _))
    · intro i j; change _ ≤ _ + ε; linarith
  refine ⟨mono, ?_⟩; intro s hs t ht le
  change rad (mix A t) ≤ rad (mix A s); rw [← reflect A t, ← reflect A s]
  apply mono
  · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · linarith

end Matrix
