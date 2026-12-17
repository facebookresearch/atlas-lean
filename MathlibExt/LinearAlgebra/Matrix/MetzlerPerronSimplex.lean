/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MetzlerPerron
public import MathlibExt.Probability.FiniteMarkovChainConvergence
import MathlibExt.Analysis.ODE.ScalarLinearUniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The normalized linear flow of an irreducible Metzler matrix

For a real square matrix `W` on a finite index type, the *normalized linear flow* is the system

  `x' = xᵀ W - (∑ₖ (xᵀ W)ₖ) xᵀ`

for a row vector `x`; it is what the linear system `z' = zᵀ W` becomes under `x = z / ∑ₖ zₖ`.
Its discrete-time counterpart is the map `x ↦ xᵀ W / ∑ₖ (xᵀ W)ₖ`. In population biology these
are Eigen's quasispecies equation and its discrete-time version, with `W` the matrix of fitness
times mutation probabilities.

Except for `sum_eq_one_of_hasDerivAt_vecMul_sub`, which holds for every real square matrix on a
finite index type, the results below concern a matrix `W` on a nonempty finite index type whose
off-diagonal entries are nonnegative and whose off-diagonal support is strongly connected
(`MetaMathlibExt.Matrix.IsSupportIrreducible`), with a vector `u` of positive entries and a real
`r` such that `uᵀ W = r uᵀ` (`IsSupportIrreducible.exists_perron` gives them); `u / ∑ᵢ uᵢ` is
then the normalized left Perron vector.

## Main results

* `IsSupportIrreducible.eq_of_vecMul_eq_smul`: a vector with nonnegative entries summing to one
  that is a left eigenvector of `W`, for any eigenvalue `μ`, has `μ = r` and equals `u / ∑ᵢ uᵢ`.
* `sum_eq_one_of_hasDerivAt_vecMul_sub`: for any real square matrix on a finite index type, the
  normalized linear flow keeps `∑ᵢ xᵢ = 1`.
* `IsSupportIrreducible.tendsto_of_hasDerivAt_vecMul_sub`: every solution of the normalized
  linear flow started at a vector with nonnegative entries summing to one converges to
  `u / ∑ᵢ uᵢ`.
* `tendsto_of_eq_inv_sum_smul_vecMul`: for `W` with positive entries on a nonempty finite index
  type, every orbit of the discrete-time map started at such a vector converges to `u / ∑ᵢ uᵢ`.
* `norm_le_of_mem_spectrum_of_vecMul_eq_smul`: for an irreducible nonnegative `W` on a nonempty
  finite index type, the eigenvalue `r` of the positive left eigenvector `u` bounds the modulus
  of every complex eigenvalue, so it is the spectral radius (the Perron root).
* `Matrix.IsIrreducible.exists_pos_vecMul_eq_smul`: such a `W` has a left eigenvector with
  positive entries for the largest modulus of a complex eigenvalue, which is positive.
-/

@[expose] public section

open Filter Topology
open scoped Matrix

namespace MetaMathlibExt.Matrix

variable {ι : Type*} [Fintype ι] {W : Matrix ι ι ℝ}

-- A vector with nonnegative entries summing to one pairs positively with a positive vector.
private theorem dotProduct_pos_of_sum_eq_one {x v : ι → ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hx1 : ∑ i, x i = 1) (hv : ∀ i, 0 < v i) : 0 < x ⬝ᵥ v := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at hx1
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hx0 j) (hv j).le)
    ⟨i, Finset.mem_univ _, mul_pos (lt_of_le_of_ne (hx0 i) (Ne.symm hi)) (hv i)⟩

/-- **Left eigenvectors in the simplex.** Let `W` be a real square matrix on a nonempty finite
index type whose off-diagonal entries are nonnegative and whose off-diagonal support is strongly
connected, and let `u` have positive entries with `uᵀ W = r uᵀ`. If `x` has nonnegative entries
with `∑ᵢ xᵢ = 1` and `xᵀ W = μ xᵀ` for a real `μ`, then `μ = r` and `x = u / ∑ᵢ uᵢ`.

Source: derived here from `IsSupportIrreducible.eq_smul_of_mulVec_eq_smul` (pairing with a
positive right eigenvector gives `μ = r`). -/
theorem IsSupportIrreducible.eq_of_vecMul_eq_smul [Nonempty ι] (hirr : IsSupportIrreducible W)
    (hW : ∀ i j, i ≠ j → 0 ≤ W i j) {r : ℝ} {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    (huW : u ᵥ* W = r • u) {μ : ℝ} {x : ι → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1)
    (hxW : x ᵥ* W = μ • x) : μ = r ∧ x = (∑ i, u i)⁻¹ • u := by
  obtain ⟨s, -, v, -, hv, hWv, -⟩ := hirr.exists_perron hW
  have hsr : s = r := eigenvalue_eq_of_dotProduct_ne_zero
    (Finset.sum_pos (fun i _ => mul_pos (hu i) (hv i)) Finset.univ_nonempty).ne' hWv huW
  have hμ : s = μ := eigenvalue_eq_of_dotProduct_ne_zero
    (dotProduct_pos_of_sum_eq_one hx0 hx1 hv).ne' hWv hxW
  subst hsr hμ
  refine ⟨rfl, ?_⟩
  have hWT : ∀ i j, i ≠ j → 0 ≤ Wᵀ i j := fun i j hij => hW j i (Ne.symm hij)
  obtain ⟨c, hc⟩ := hirr.transpose.eq_smul_of_mulVec_eq_smul hWT hu
    (by rw [Matrix.mulVec_transpose, huW]) (by rw [Matrix.mulVec_transpose, hxW])
  have hsu : 0 < ∑ i, u i := Finset.sum_pos (fun i _ => hu i) Finset.univ_nonempty
  have hsum : c * ∑ i, u i = 1 := by
    rw [← hx1, hc]
    simp [Finset.mul_sum]
  rw [hc, eq_inv_of_mul_eq_one_left hsum]

/-! ### The continuous-time flow -/

-- The total `∑ₖ (yᵀ W)ₖ` depends continuously on `y`.
private theorem continuous_sum_vecMul (W : Matrix ι ι ℝ) :
    Continuous fun y : ι → ℝ => ∑ k, (y ᵥ* W) k := by
  simp only [Matrix.vecMul, dotProduct]
  fun_prop

-- If `x' = xᵀ W - (∑ₖ (xᵀ W)ₖ) xᵀ` at every `t ≥ 0`, the total `∑ₖ (x(t)ᵀ W)ₖ` is continuous on
-- `[0, ∞)`.
private theorem continuousOn_sum_vecMul {x : ℝ → ι → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (x t ᵥ* W - (∑ k, (x t ᵥ* W) k) • x t) t) :
    ContinuousOn (fun s => ∑ k, (x s ᵥ* W) k) (Set.Ici 0) :=
  (continuous_sum_vecMul W).comp_continuousOn fun s hs =>
    (hx s hs).continuousAt.continuousWithinAt

/-- **The normalized linear flow keeps total mass one.** Let `W` be a real square matrix on a
finite index type and let `x : ℝ → (ι → ℝ)` satisfy `x' = xᵀ W - (∑ₖ (xᵀ W)ₖ) xᵀ` at every
`t ≥ 0`. If `∑ᵢ xᵢ(0) = 1`, then `∑ᵢ xᵢ(t) = 1` for every `t ≥ 0`.

Source: derived here (`1 - ∑ᵢ xᵢ` solves the linear equation `d' = -φ d` with the continuous
coefficient `φ = ∑ₖ (xᵀ W)ₖ`, so `MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul` applies). -/
theorem sum_eq_one_of_hasDerivAt_vecMul_sub {x : ℝ → ι → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (x t ᵥ* W - (∑ k, (x t ᵥ* W) k) • x t) t)
    (hx1 : ∑ i, x 0 i = 1) {t : ℝ} (ht : 0 ≤ t) : ∑ i, x t i = 1 := by
  set φ : ℝ → ℝ := fun s => ∑ k, (x s ᵥ* W) k with hφ_def
  have hd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt (fun s => 1 - ∑ i, x s i)
      (-φ s * (1 - ∑ i, x s i)) s := by
    intro s hs0
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hasDerivAt_pi.1 (hx s hs0)) i
    convert h.const_sub 1 using 1
    simp only [hφ_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    ring
  have h0 := MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul isPreconnected_Ici
    (continuousOn_sum_vecMul hx).neg hd (Set.mem_Ici.2 le_rfl) (by simp [hx1]) t ht
  linarith

/-- **Convergence of the normalized linear flow.** Let `W` be a real square matrix on a nonempty
finite index type whose off-diagonal entries are nonnegative and whose off-diagonal support is
strongly connected, and let `u` have positive entries with `uᵀ W = r uᵀ`. Then every
`x : ℝ → (ι → ℝ)` with `x' = xᵀ W - (∑ₖ (xᵀ W)ₖ) xᵀ` at every `t ≥ 0`, whose initial value has
nonnegative entries with `∑ᵢ xᵢ(0) = 1`, satisfies `x(t) → u / ∑ᵢ uᵢ` as `t → ∞`.

Dalmau (2017), Proposition 2.1, states this for Eigen's quasispecies matrix `W = diag(f) M`,
which has positive entries.

Source: derived here from `IsSupportIrreducible.tendsto_normalize` through the substitution
`z = e^{∫₀ᵗ φ} x`, `φ = ∑ₖ (xᵀ W)ₖ`, which solves `z' = zᵀ W`; J. Dalmau, *Asymptotic behavior of
Eigen's quasispecies model*, arXiv:1704.07280v1 (2017), Section 2, Proposition 2.1. -/
theorem IsSupportIrreducible.tendsto_of_hasDerivAt_vecMul_sub [Nonempty ι]
    (hirr : IsSupportIrreducible W) (hW : ∀ i j, i ≠ j → 0 ≤ W i j) {r : ℝ} {u : ι → ℝ}
    (hu : ∀ i, 0 < u i) (huW : u ᵥ* W = r • u) {x : ℝ → ι → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (x t ᵥ* W - (∑ k, (x t ᵥ* W) k) • x t) t)
    (hx0 : ∀ i, 0 ≤ x 0 i) (hx1 : ∑ i, x 0 i = 1) :
    Tendsto x atTop (𝓝 ((∑ i, u i)⁻¹ • u)) := by
  set φ : ℝ → ℝ := fun s => ∑ k, (x s ᵥ* W) k with hφ_def
  -- an antiderivative `Φ` of `φ` on `[0, ∞)`: integrate `s ↦ φ (max s 0)`, which is continuous
  set c : ℝ → ℝ := fun s => φ (max s 0) with hc_def
  have hc : Continuous c := (continuousOn_sum_vecMul hx).comp_continuous
    (continuous_id.max continuous_const) fun s => le_max_right s 0
  set Φ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, c s with hΦ_def
  have hΦ0 : Φ 0 = 0 := by simp [hΦ_def]
  have hΦ : ∀ t, 0 ≤ t → HasDerivAt Φ (φ t) t := fun t ht => by
    have h := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
    simpa only [hc_def, max_eq_left ht] using h
  set z : ℝ → ι → ℝ := fun s => Real.exp (Φ s) • x s with hz_def
  have hz : ∀ t, 0 ≤ t → HasDerivAt z (Wᵀ *ᵥ z t) t := by
    intro t ht
    have h := ((hΦ t ht).exp).smul (hx t ht)
    convert h using 1
    rw [Matrix.mulVec_transpose, hz_def]
    simp only [Matrix.smul_vecMul, smul_sub, smul_smul]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hz0 : z 0 = x 0 := by simp [hz_def, hΦ0]
  have hx0' : x 0 ≠ 0 := by
    intro h
    simp [h] at hx1
  have hWT : ∀ i j, i ≠ j → 0 ≤ Wᵀ i j := fun i j hij => hW j i (Ne.symm hij)
  have hlim := hirr.transpose.tendsto_normalize hWT hu (by rw [Matrix.mulVec_transpose, huW]) hz
    (by rw [hz0]; exact hx0) (by rw [hz0]; exact hx0')
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hsum := sum_eq_one_of_hasDerivAt_vecMul_sub hx hx1 ht
  have he : Real.exp (Φ t) ≠ 0 := (Real.exp_pos _).ne'
  simp only [hz_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum, mul_one, smul_smul,
    inv_mul_cancel₀ he, one_smul]

/-! ### The discrete-time map -/

/-- **Convergence of the normalized linear map.** Let `W` be a real square matrix on a nonempty
finite index type with positive entries, and let `u` have positive entries with `uᵀ W = r uᵀ`.
Then every sequence `x : ℕ → (ι → ℝ)` with `x(n + 1) = x(n)ᵀ W / ∑ₖ (x(n)ᵀ W)ₖ` for every `n`,
whose initial value has nonnegative entries with `∑ᵢ xᵢ(0) = 1`, satisfies `x(n) → u / ∑ᵢ uᵢ`
as `n → ∞`.

Dalmau (2017), Section 2, states this for the deterministic Moran model of quasispecies, whose
matrix `W = diag(f) M` has positive entries.

Source: derived here from `MathlibExt.Probability.FiniteMarkovChainConvergence.tendsto_pow_apply`,
applied to the stochastic matrix `P i j = W i j vⱼ / (r vᵢ)` built from a positive `v` with
`W v = r v`; J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1
(2017), Section 2, the remark after Proposition 2.1. -/
theorem tendsto_of_eq_inv_sum_smul_vecMul [Nonempty ι] (hW : ∀ i j, 0 < W i j)
    {r : ℝ} {u : ι → ℝ} (hu : ∀ i, 0 < u i) (huW : u ᵥ* W = r • u) {x : ℕ → ι → ℝ}
    (hx : ∀ n, x (n + 1) = (∑ k, (x n ᵥ* W) k)⁻¹ • (x n ᵥ* W)) (hx0 : ∀ i, 0 ≤ x 0 i)
    (hx1 : ∑ i, x 0 i = 1) : Tendsto x atTop (𝓝 ((∑ i, u i)⁻¹ • u)) := by
  classical
  have hirr : IsSupportIrreducible W := .of_forall_ne_zero fun i j _ => (hW i j).ne'
  obtain ⟨s, -, v, -, hv, hWv, -⟩ := hirr.exists_perron fun i j _ => (hW i j).le
  have huv : 0 < u ⬝ᵥ v := Finset.sum_pos (fun i _ => mul_pos (hu i) (hv i)) Finset.univ_nonempty
  have hsr : s = r := eigenvalue_eq_of_dotProduct_ne_zero huv.ne' hWv huW
  subst hsr
  have hWv' : ∀ i, ∑ j, W i j * v j = s * v i := fun i => by
    simpa [Matrix.mulVec, dotProduct] using congrFun hWv i
  have hs : 0 < s := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hpos : 0 < ∑ j, W i j * v j :=
      Finset.sum_pos (fun j _ => mul_pos (hW i j) (hv j)) Finset.univ_nonempty
    rw [hWv' i] at hpos
    exact pos_of_mul_pos_left hpos (hv i).le
  set P : Matrix ι ι ℝ := Matrix.of fun i j => W i j * v j / (s * v i) with hP
  have hPpos : ∀ i j, 0 < P i j := fun i j =>
    div_pos (mul_pos (hW i j) (hv j)) (mul_pos hs (hv i))
  have hPst : P ∈ Matrix.rowStochastic ℝ ι := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j => (hPpos i j).le, fun i => ?_⟩
    simp only [hP, Matrix.of_apply, ← Finset.sum_div, hWv' i]
    exact div_self (mul_pos hs (hv i)).ne'
  have hPprim : P.IsPrimitive :=
    ⟨fun i j => (hPpos i j).le, ⟨1, one_pos, fun i j => by simpa using hPpos i j⟩⟩
  set π : ι → ℝ := fun j => u j * v j / (u ⬝ᵥ v) with hπ
  have hπ0 : ∀ j, 0 ≤ π j := fun j => div_nonneg (mul_pos (hu j) (hv j)).le huv.le
  have hπ1 : ∑ j, π j = 1 := by
    simp only [hπ, ← Finset.sum_div]
    exact div_self huv.ne'
  have huW' : ∀ j, ∑ i, u i * W i j = s * u j := fun j => by
    simpa [Matrix.vecMul, dotProduct] using congrFun huW j
  have hπP : π ᵥ* P = π := by
    funext j
    have h : ∀ i, π i * P i j = v j / (s * (u ⬝ᵥ v)) * (u i * W i j) := by
      intro i
      simp only [hπ, hP, Matrix.of_apply]
      field_simp [(hv i).ne', hs.ne', huv.ne']
    change ∑ i, π i * P i j = π j
    rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.mul_sum, huW' j, hπ]
    field_simp [hs.ne', huv.ne']
  have hpow : ∀ n i j, (W ^ n) i j = s ^ n * v i * (P ^ n) i j / v j := by
    intro n
    induction n with
    | zero =>
      intro i j
      by_cases h : i = j
      · subst h
        simp [(hv i).ne']
      · simp [h]
    | succ n ih =>
      intro i j
      rw [pow_succ W n, pow_succ P n, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum,
        Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ih]
      simp only [hP, Matrix.of_apply]
      field_simp [(hv k).ne', (hv j).ne', hs.ne']
      ring
  -- the orbit is the normalized row `x 0 ᵥ* W ^ n`
  set y : ℕ → ι → ℝ := fun n => x 0 ᵥ* W ^ n with hy
  have hy0 : ∀ n j, 0 ≤ y n j := fun n j => Finset.sum_nonneg fun i _ =>
    mul_nonneg (hx0 i) (Matrix.pow_apply_nonneg (fun a b => (hW a b).le) n i j)
  have hysucc : ∀ n, y (n + 1) = y n ᵥ* W := fun n => by
    simp only [hy, pow_succ, Matrix.vecMul_vecMul]
  have hypos : ∀ n, 0 < ∑ k, y n k := by
    intro n
    induction n with
    | zero => simp [hy, hx1]
    | succ n ih =>
      obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (by simpa using ih :
        ∑ k : ι, (0 : ℝ) < ∑ k, y n k)
      obtain ⟨j⟩ := ‹Nonempty ι›
      refine Finset.sum_pos' (fun k _ => hy0 _ k) ⟨j, Finset.mem_univ _, ?_⟩
      rw [hysucc]
      exact Finset.sum_pos' (fun l _ => mul_nonneg (hy0 n l) (hW l j).le)
        ⟨i, Finset.mem_univ _, mul_pos hi (hW i j)⟩
  have hxy : ∀ n, x n = (∑ k, y n k)⁻¹ • y n := by
    intro n
    induction n with
    | zero => simp [hy, hx1]
    | succ n ih =>
      rw [hx n, ih, Matrix.smul_vecMul, ← hysucc]
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, smul_smul]
      congr 1
      have h1 := (hypos n).ne'
      have h2 := (hypos (n + 1)).ne'
      field_simp
  -- scaled rows converge to a positive multiple of `u`
  set c : ℝ := (x 0 ⬝ᵥ v) / (u ⬝ᵥ v) with hc
  have hc0 : 0 < c := div_pos (dotProduct_pos_of_sum_eq_one hx0 hx1 hv) huv
  have hlim : Tendsto (fun n => (s ^ n)⁻¹ • y n) atTop (𝓝 (c • u)) := by
    refine tendsto_pi_nhds.2 fun j => ?_
    have hterm : ∀ n, ((s ^ n)⁻¹ • y n) j = ∑ i, x 0 i * v i / v j * (P ^ n) i j := by
      intro n
      simp only [Pi.smul_apply, smul_eq_mul, hy, Matrix.vecMul, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hpow]
      field_simp [(hv j).ne', (pow_pos hs n).ne']
    simp_rw [hterm]
    have hgoal : (c • u) j = ∑ i, x 0 i * v i / v j * π j := by
      simp only [Pi.smul_apply, smul_eq_mul, hc, hπ, ← Finset.sum_mul, ← Finset.sum_div]
      simp only [dotProduct]
      field_simp [(hv j).ne', huv.ne']
    rw [hgoal]
    exact tendsto_finsetSum _ fun i _ =>
      (MathlibExt.Probability.FiniteMarkovChainConvergence.tendsto_pow_apply
        hPst hPprim hπ0 hπ1 hπP i j).const_mul _
  have hsumlim : Tendsto (fun n => ∑ k, ((s ^ n)⁻¹ • y n) k) atTop (𝓝 (∑ k, (c • u) k)) :=
    tendsto_finsetSum _ fun k _ => (tendsto_pi_nhds.1 hlim) k
  have hsu : 0 < ∑ k, u k := Finset.sum_pos (fun i _ => hu i) Finset.univ_nonempty
  have hne : ∑ k, (c • u) k ≠ 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact (mul_pos hc0 hsu).ne'
  have hmain := (hsumlim.inv₀ hne).smul hlim
  have hval : (∑ k, (c • u) k)⁻¹ • (c • u) = (∑ i, u i)⁻¹ • u := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, smul_smul]
    congr 1
    field_simp [hc0.ne', hsu.ne']
  rw [hval] at hmain
  refine hmain.congr fun n => ?_
  rw [hxy n]
  have hsn : (s ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_pos hs n).ne'
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, smul_smul]
  congr 1
  have := (hypos n).ne'
  field_simp

/-! ### The Perron root is the spectral radius -/

/-- **The Perron root is the spectral radius.** Let `W` be a real square matrix on a nonempty
finite index type with nonnegative entries that is irreducible: for all indices `i`, `j` there is
a path `i = i₀, i₁, …, i_k = j` of length `k ≥ 1` with `W_{i_{t-1} i_t} > 0` for every `t`. Let
`u` have positive entries with `uᵀ W = r uᵀ`. Then `r` is a complex eigenvalue of `W` (a point of
the spectrum of its complexification), and every complex eigenvalue `μ` of `W` has `‖μ‖ ≤ r`.

Source: derived here from `Matrix.IsIrreducible.perron_frobenius`. -/
theorem norm_le_of_mem_spectrum_of_vecMul_eq_smul [DecidableEq ι] [Nonempty ι]
    (hA : W.IsIrreducible) {r : ℝ} {u : ι → ℝ} (hu : ∀ i, 0 < u i) (huW : u ᵥ* W = r • u) :
    (r : ℂ) ∈ spectrum ℂ (W.map (algebraMap ℝ ℂ)) ∧
      ∀ μ ∈ spectrum ℂ (W.map (algebraMap ℝ ℂ)), ‖μ‖ ≤ r := by
  obtain ⟨s, v, -, hv, hWv, hbound⟩ := hA.perron_frobenius
  have hsr : s = r := eigenvalue_eq_of_dotProduct_ne_zero
    (Finset.sum_pos (fun i _ => mul_pos (hu i) (hv i)) Finset.univ_nonempty).ne' hWv huW
  subst hsr
  have hv0 : v ≠ 0 := fun h => by
    obtain ⟨i⟩ := ‹Nonempty ι›
    simpa [h] using hv i
  refine ⟨mem_spectrum_of_mulVec_eq_smul hv0 hWv, fun μ hμ => hbound μ ?_⟩
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one] at hμ
  exact hμ

open MathlibExt.LinearAlgebra.Matrix.PerronFrobeniusWanted in
/-- **Positive left Perron vector of an irreducible matrix.** Let $A$ be a real square matrix
with rows and columns indexed by a nonempty finite set $S$, and suppose $A$ is irreducible: its
entries are nonnegative, and for all $i, j \in S$ there is a path $i = i_0, i_1, \dots, i_k = j$
of length $k \ge 1$ with $A_{i_{t-1} i_t} > 0$ for every $t$. Let $r$ be the largest absolute
value $|\mu|$ of a complex eigenvalue $\mu$ of $A$, that is, of a complex number $\mu$ with
$\det(\mu E - A_{\mathbb{C}}) = 0$, where $E$ is the identity matrix and $A_{\mathbb{C}}$ is the
complexification of $A$. Then $r > 0$, and there is a vector $w \in \mathbb{R}^S$ with $w_i > 0$
for every $i \in S$ such that $w^{\mathsf T} A = r\, w^{\mathsf T}$, that is,
$\sum_{i \in S} w_i A_{ij} = r\, w_j$ for every $j \in S$.

Source: [A. E. Brouwer and W. H. Haemers, *Spectra of graphs* (§2.2, Theorem 2.2.1 (i), (iii)
and (iv), p. 22, and the proof of (iv), p. 23)][brouwer2011spectra], where irreducibility asks
for a positive $(i, j)$ entry of some power of $A$ without saying whether the zeroth power
counts. -/
theorem _root_.Matrix.IsIrreducible.exists_pos_vecMul_eq_smul [DecidableEq ι] [Nonempty ι]
    (hA : W.IsIrreducible) {r : ℝ}
    (hr : IsGreatest {x : ℝ | ∃ μ : ℂ,
      (μ • (1 : Matrix ι ι ℂ) - toComplexMatrix W).det = 0 ∧ ‖μ‖ = x} r) :
    0 < r ∧ ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ w ᵥ* W = r • w := by
  obtain ⟨s, v, hs, hv, hWv, -⟩ := hA.transpose.perron_frobenius
  have hvW : v ᵥ* W = s • v := by rw [← Matrix.mulVec_transpose]; exact hWv
  obtain ⟨hsmem, hbound⟩ := norm_le_of_mem_spectrum_of_vecMul_eq_smul hA hv hvW
  have key : ∀ μ : ℂ, μ ∈ spectrum ℂ (W.map (algebraMap ℝ ℂ)) ↔
      (μ • (1 : Matrix ι ι ℂ) - toComplexMatrix W).det = 0 := by
    intro μ
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      Algebra.algebraMap_eq_smul_one]
    rfl
  have hsr : s = r := by
    apply le_antisymm
    · exact hr.2 ⟨s, (key s).mp hsmem, by rw [Complex.norm_real, Real.norm_of_nonneg hs.le]⟩
    · obtain ⟨μ, hμ, rfl⟩ := hr.1
      exact hbound μ ((key μ).mpr hμ)
  subst hsr
  exact ⟨hs, v, hv, hvW⟩

end MetaMathlibExt.Matrix
