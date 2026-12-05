/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.Real

import MathlibExt.Probability.FiniteMarkovChainConvergence
import MathlibExt.Probability.MarkovChain.AbsorptionProbability
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Topology.Order.Compact

/-!
# Abel means of a finite stochastic matrix

Let `P` be a row-stochastic matrix on a finite state space `S`
(`P ∈ Matrix.rowStochastic ℝ S`). For `0 < u ≤ 1` the matrix `1 - (1 - u) • P` is invertible, and
the *Abel resolvent* `u • (1 - (1 - u) • P)⁻¹` is again row-stochastic. It is the Abel mean
`∑ₜ u (1 - u)ᵗ Pᵗ` of the powers of `P`, a Neumann series, as `(1 - u) • P` is nonnegative with
row sums `1 - u < 1`. The proofs here do not use the series, only the resolvent's defining
equation `(1 - (1 - u) • P) * R = u • 1`.

The Abel resolvent converges, as `u → 0⁺`, to the matrix all of whose rows equal the stationary
distribution of `P` whenever that distribution is unique. Unlike the powers `Pⁿ`, it needs no
aperiodicity: for the two-state swap chain `Pⁿ` oscillates, while the Abel resolvent converges to
the matrix with all entries `1 / 2`. The proof is by compactness: every cluster point of the Abel
resolvent is row-stochastic and each of its rows is stationary. Uniqueness holds, for instance,
when some state `r` is reached from every state `i` with positive probability, `0 < (P ^ n) i r`
for some `n`: then every harmonic function of `P` is constant, by the maximum principle
`Matrix.eq_of_harmonic`. `Matrix.exists_pow_apply_pos_iff_reflTransGen` gives this condition from
a path of transitions of positive probability.

## Main results

* `Matrix.isCompact_rowStochastic`: the row-stochastic matrices form a compact set.
* `Matrix.isUnit_one_sub_smul_of_mem_rowStochastic`: `1 - c • P` is invertible for a
  row-stochastic `P` and `|c| < 1`.
* `smul_inv_one_sub_smul_mem_rowStochastic`: for `0 < u ≤ 1` the Abel resolvent
  `u • (1 - (1 - u) • P)⁻¹` is row-stochastic.
* `vecMul_smul_inv_one_sub_smul_eq_self`: for `0 < u ≤ 1` a stationary vector of `P` is
  stationary for the Abel resolvent.
* `eq_of_mulVec_eq_self_of_reachable`: if some state `r` is reached from every state with
  positive probability (`∀ i, ∃ n, 0 < (P ^ n) i r`), every function `h` with `P *ᵥ h = h` is
  constant; this is the case `B = {r}` of the maximum principle `Matrix.eq_of_harmonic`.
* `eq_of_vecMul_eq_self_of_reachable`, `existsUnique_stationary_of_reachable`: under the same
  hypothesis, any two vectors `w` of total mass `1` with `w ᵥ* P = w` agree, so `P` has exactly
  one stationary distribution.
* `vecMul_smul_inv_one_sub_smul_nonneg_and_sum_eq_one`: for `0 < u ≤ 1` the Abel resolvent maps
  probability vectors to probability vectors.
* `tendsto_of_tendsto_mul_sub`: if `π` is the only stationary distribution of a square matrix `P`,
  a family of matrices that is row-stochastic eventually along a filter, and with `C * P - C → 0`
  along it, tends to the matrix all of whose rows are `π`; `tendsto_sub_of_eq_smul` gives
  `C * P - C → 0` when it is a vanishing multiple of `H - 1` for row-stochastic `H`.
* `tendsto_smul_inv_one_sub_smul_nhdsGT_zero`: if `π` is the only stationary distribution of `P`,
  the Abel resolvent tends to the matrix all of whose rows are `π` as `u → 0⁺`.
* `tendsto_smul_inv_one_sub_smul_nhdsLE_one`: the Abel resolvent tends to the identity matrix as
  `u → 1` with `u ≤ 1`.

## References

* D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed., American
  Mathematical Society (2017), Section 1.5.4 (uniqueness of the stationary distribution of an
  irreducible chain from its harmonic functions, Lemma 1.16 and Corollary 1.17).
-/

@[expose] public section

open Filter Matrix Topology

namespace Matrix

variable {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}

/-- **Compactness of the set of row-stochastic matrices.** The row-stochastic real matrices over a
finite index type form a compact set.

Source: derived here; the set is closed and lies in the box of matrices with entries in
`[0, 1]`. -/
theorem isCompact_rowStochastic : IsCompact (rowStochastic ℝ S : Set (Matrix S S ℝ)) := by
  have hbox : IsCompact (Set.univ.pi fun _ : S => Set.univ.pi fun _ : S => Set.Icc (0 : ℝ) 1 :
      Set (Matrix S S ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hclosed : IsClosed (rowStochastic ℝ S : Set (Matrix S S ℝ)) := by
    have hset : (rowStochastic ℝ S : Set (Matrix S S ℝ)) =
        (⋂ i, ⋂ j, {M : Matrix S S ℝ | 0 ≤ M i j}) ∩
          ⋂ i, {M : Matrix S S ℝ | ∑ j, M i j = 1} := by
      ext M
      simp only [SetLike.mem_coe, mem_rowStochastic_iff_sum, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq]
    rw [hset]
    exact (isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const (continuous_id.matrix_elem i j)).inter
      (isClosed_iInter fun i => isClosed_eq
        (continuous_finsetSum _ fun j _ => continuous_id.matrix_elem i j) continuous_const)
  refine hbox.of_isClosed_subset hclosed fun M hM => ?_
  simp only [Set.mem_univ_pi, Set.mem_Icc]
  exact fun i j => ⟨nonneg_of_mem_rowStochastic hM, le_one_of_mem_rowStochastic hM⟩

/-- **Invertibility of `1 - c • P` for a stochastic matrix `P`.** If `P` is row-stochastic and
`|c| < 1`, the matrix `1 - c • P` is invertible.

Source: derived here: a solution of `x = c • (P *ᵥ x)` satisfies `|x i| ≤ |c| max_j |x j|` for
every `i`, so it vanishes. `Matrix.isUnit_one_sub_of_spectralRadius_lt_one` proves the
invertibility of `1 - K` for any `K` of spectral radius below `1`. -/
theorem isUnit_one_sub_smul_of_mem_rowStochastic (hP : P ∈ rowStochastic ℝ S) {c : ℝ}
    (hc : |c| < 1) : IsUnit (1 - c • P) := by
  rw [← mulVec_injective_iff_isUnit]
  intro x y hxy
  have h0 : (1 - c • P) *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  rw [sub_mulVec, one_mulVec, smul_mulVec, sub_eq_zero] at h0
  have hv : ∀ i, (x - y) i = c * ∑ j, P i j * (x - y) j := by
    intro i
    simpa only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct] using congrFun h0 i
  rcases isEmpty_or_nonempty S with hS | hS
  · exact funext fun i => (IsEmpty.false i).elim
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => |(x - y) i|
  have hle : |(x - y) i₀| ≤ |c| * |(x - y) i₀| := by
    calc |(x - y) i₀| = |c| * |∑ j, P i₀ j * (x - y) j| := by rw [hv i₀, abs_mul]
      _ ≤ |c| * ∑ j, P i₀ j * |(x - y) i₀| := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => ?_)) (abs_nonneg c)
        rw [abs_mul, abs_of_nonneg (nonneg_of_mem_rowStochastic hP)]
        exact mul_le_mul_of_nonneg_left (hi₀ j) (nonneg_of_mem_rowStochastic hP)
      _ = |c| * |(x - y) i₀| := by
        rw [← Finset.sum_mul, sum_row_of_mem_rowStochastic hP, one_mul]
  have hzero : |(x - y) i₀| ≤ 0 := by
    by_contra hpos
    have := mul_lt_mul_of_pos_right hc (lt_of_not_ge hpos)
    linarith
  funext i
  have hi : (x - y) i = 0 := abs_nonpos_iff.mp ((hi₀ i).trans hzero)
  simpa [sub_eq_zero] using hi

end Matrix

namespace MathlibExt.Probability.AbelResolvent

variable {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}

/-- `(1 - (1 - u) • P)⁻¹` is a genuine inverse for `0 < u ≤ 1`. -/
private theorem isUnit_det_one_sub_smul (hP : P ∈ rowStochastic ℝ S) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u ≤ 1) : IsUnit (1 - (1 - u) • P).det :=
  (isUnit_iff_isUnit_det _).1 <|
    isUnit_one_sub_smul_of_mem_rowStochastic hP (abs_lt.2 ⟨by linarith, by linarith⟩)

/-- The defining equation of the Abel resolvent, multiplied on the left. -/
private theorem one_sub_smul_mul_resolvent (hP : P ∈ rowStochastic ℝ S) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u ≤ 1) : (1 - (1 - u) • P) * (u • (1 - (1 - u) • P)⁻¹) = u • 1 := by
  rw [mul_smul_comm, mul_nonsing_inv _ (isUnit_det_one_sub_smul hP hu0 hu1)]

/-- The defining equation of the Abel resolvent, multiplied on the right. -/
private theorem resolvent_mul_one_sub_smul (hP : P ∈ rowStochastic ℝ S) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u ≤ 1) : (u • (1 - (1 - u) • P)⁻¹) * (1 - (1 - u) • P) = u • 1 := by
  rw [smul_mul_assoc, nonsing_inv_mul _ (isUnit_det_one_sub_smul hP hu0 hu1)]

/-- `R = u • 1 + (1 - u) • (P * R)` for the Abel resolvent `R`. -/
private theorem resolvent_eq_left (hP : P ∈ rowStochastic ℝ S) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u ≤ 1) :
    u • (1 - (1 - u) • P)⁻¹ = u • 1 + (1 - u) • (P * (u • (1 - (1 - u) • P)⁻¹)) := by
  have h := one_sub_smul_mul_resolvent hP hu0 hu1
  rw [sub_mul, one_mul, smul_mul_assoc] at h
  rw [← h]
  abel

/-- `R = u • 1 + (1 - u) • (R * P)` for the Abel resolvent `R`. -/
private theorem resolvent_eq_right (hP : P ∈ rowStochastic ℝ S) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u ≤ 1) :
    u • (1 - (1 - u) • P)⁻¹ = u • 1 + (1 - u) • ((u • (1 - (1 - u) • P)⁻¹) * P) := by
  have h := resolvent_mul_one_sub_smul hP hu0 hu1
  rw [mul_sub, mul_one, mul_smul_comm] at h
  rw [← h]
  abel

/-- **The Abel resolvent of a stochastic matrix is stochastic.** If `P` is row-stochastic and
`0 < u ≤ 1`, the matrix `u • (1 - (1 - u) • P)⁻¹` is row-stochastic: its entries are nonnegative
and its rows sum to `1`.

Source: derived here. The entries of `M = (1 - (1 - u) • P)⁻¹` satisfy
`M i j = 1 i j + (1 - u) ∑ₖ P i k M k j`; if column `j` of `M` is smallest at row `i₀`, this
forces `u M i₀ j ≥ 0`, so the column is nonnegative. The row sums follow from
`(1 - (1 - u) • P) *ᵥ 1 = u • 1`.
`Matrix.inv_one_sub_nonneg` proves the nonnegativity of `(1 - K)⁻¹` for an entrywise nonnegative
`K` of spectral radius below `1`. -/
theorem smul_inv_one_sub_smul_mem_rowStochastic (hP : P ∈ rowStochastic ℝ S) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) : u • (1 - (1 - u) • P)⁻¹ ∈ rowStochastic ℝ S := by
  have hdet := isUnit_det_one_sub_smul hP hu0 hu1
  set M := (1 - (1 - u) • P)⁻¹ with hM
  have hleft : (1 - (1 - u) • P) * M = 1 := mul_nonsing_inv _ hdet
  have hright : M * (1 - (1 - u) • P) = 1 := nonsing_inv_mul _ hdet
  have hfix : ∀ i j, M i j = (1 : Matrix S S ℝ) i j + (1 - u) * ∑ k, P i k * M k j := by
    intro i j
    have h : M - (1 - u) • (P * M) = 1 := by rw [← hleft, sub_mul, one_mul, smul_mul_assoc]
    have h' := congrFun (congrFun h i) j
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at h'
    linarith
  have hnonneg : ∀ i j, 0 ≤ M i j := by
    intro i j
    have : Nonempty S := ⟨i⟩
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun k => M k j
    have hδ : 0 ≤ (1 : Matrix S S ℝ) i₀ j := by
      rw [Matrix.one_apply]
      split_ifs <;> norm_num
    have hsum : M i₀ j ≤ ∑ k, P i₀ k * M k j := by
      calc M i₀ j = ∑ k, P i₀ k * M i₀ j := by
            rw [← Finset.sum_mul, sum_row_of_mem_rowStochastic hP, one_mul]
        _ ≤ ∑ k, P i₀ k * M k j := Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (hi₀ k) (nonneg_of_mem_rowStochastic hP)
    have h1 : (1 - u) * M i₀ j ≤ (1 - u) * ∑ k, P i₀ k * M k j :=
      mul_le_mul_of_nonneg_left hsum (by linarith)
    have h2 := hfix i₀ j
    have h3 : 0 ≤ u * M i₀ j := by nlinarith
    exact (nonneg_of_mul_nonneg_right h3 hu0).trans (hi₀ i)
  refine ⟨fun i j => ?_, ?_⟩
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg hu0.le (hnonneg i j)
  · have hA1 : (1 - (1 - u) • P) *ᵥ (1 : S → ℝ) = u • (1 : S → ℝ) := by
      rw [sub_mulVec, one_mulVec, smul_mulVec, one_vecMul_of_mem_rowStochastic hP]
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
      ring
    rw [smul_mulVec, ← mulVec_smul, ← hA1, mulVec_mulVec, hright, one_mulVec]

/-- **Stationary vectors of a stochastic matrix are stationary for its Abel resolvent.** If `P`
is row-stochastic, `π ᵥ* P = π` and `0 < u ≤ 1`, then `π ᵥ* (u • (1 - (1 - u) • P)⁻¹) = π`;
neither nonnegativity nor normalization of `π` is needed.

Source: derived here, from `π ᵥ* (1 - (1 - u) • P) = u • π`. -/
theorem vecMul_smul_inv_one_sub_smul_eq_self (hP : P ∈ rowStochastic ℝ S) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) {π : S → ℝ} (hπ : π ᵥ* P = π) :
    π ᵥ* (u • (1 - (1 - u) • P)⁻¹) = π := by
  have h := congrArg (fun M => π ᵥ* M) (one_sub_smul_mul_resolvent hP hu0 hu1)
  rw [← vecMul_vecMul, vecMul_sub, vecMul_one, vecMul_smul π (1 - u) P, hπ,
    vecMul_smul π u (1 : Matrix S S ℝ), vecMul_one] at h
  have hπu : π - (1 - u) • π = u • π := by module
  rw [hπu, smul_vecMul] at h
  exact smul_right_injective _ hu0.ne' h

/-- **Harmonic functions of a stochastic matrix with a state reachable from all are constant.**
Let `P` be row-stochastic and `r` a state reached from every state with positive probability: for
every state `i` there is `n` with `0 < (P ^ n) i r`. If `P *ᵥ h = h`, then `h i = h r` for every
state `i`.

Source: the case `B = {r}` of the maximum principle `Matrix.eq_of_harmonic`, which compares `h`
with the constant function `h r`; compare Levin, Peres and Wilmer, Lemma 1.16, for irreducible
chains. -/
theorem eq_of_mulVec_eq_self_of_reachable (hP : P ∈ rowStochastic ℝ S) {r : S}
    (hr : ∀ i, ∃ n, 0 < (P ^ n) i r) {h : S → ℝ} (hh : P *ᵥ h = h) (i : S) : h i = h r := by
  refine Matrix.eq_of_harmonic hP (B := {r}) (f := h) (g := fun _ => h r)
    (fun x _ => ?_) (fun x _ => ?_) (fun x _ => ?_) (fun b hb => ?_) i
  · obtain ⟨n, hn⟩ := hr x
    exact ⟨n, r, Set.mem_singleton r, hn⟩
  · simpa [mulVec, dotProduct] using (congrFun hh x).symm
  · rw [← Finset.sum_mul, sum_row_of_mem_rowStochastic hP, one_mul]
  · rw [Set.mem_singleton_iff.1 hb]

/-- A cluster point of a function that converges is its limit. -/
private theorem eq_of_mapClusterPt_of_tendsto {α X : Type*} [TopologicalSpace X] [T2Space X]
    {l : Filter α} {g : α → X} {x y : X} (hx : MapClusterPt x l g) (hg : Tendsto g l (𝓝 y)) :
    x = y := by
  have hc : ClusterPt x (𝓝 y) := hx.clusterPt.mono hg
  by_contra hne
  exact hc.ne (disjoint_iff.1 (disjoint_nhds_nhds.2 hne))

/-- Entries of `M - 1` lie in `[-1, 1]` for a row-stochastic `M`. -/
private theorem abs_apply_sub_one_apply_le {M : Matrix S S ℝ} (hM : M ∈ rowStochastic ℝ S)
    (i j : S) : |M i j - (1 : Matrix S S ℝ) i j| ≤ 1 := by
  have h0 := nonneg_of_mem_rowStochastic hM (i := i) (j := j)
  have h1 := le_one_of_mem_rowStochastic hM (i := i) (j := j)
  rw [Matrix.one_apply]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- **Vanishing multiples of `H - 1` for stochastic matrices `H`.** Let `l` be a filter on a type
`α`, let `F G H : α → Matrix S S ℝ` and `c : α → ℝ` with `c a → 0` along `l`, and suppose that,
eventually along `l`, `0 ≤ c a`, `H a` is row-stochastic and `F a - G a = c a • (H a - 1)`. Then
`F a - G a → 0` along `l`.

Source: derived here, as every entry of `H a - 1` lies in `[-1, 1]`. -/
theorem tendsto_sub_of_eq_smul {α : Type*} {l : Filter α} {F G H : α → Matrix S S ℝ}
    {c : α → ℝ} (hc : Tendsto c l (𝓝 0))
    (hev : ∀ᶠ a in l, 0 ≤ c a ∧ H a ∈ rowStochastic ℝ S ∧ F a - G a = c a • (H a - 1)) :
    Tendsto (fun a => F a - G a) l (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  refine squeeze_zero_norm' ?_ hc
  filter_upwards [hev] with a ⟨hca, hH, hFG⟩
  rw [hFG, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hca]
  calc c a * |H a i j - (1 : Matrix S S ℝ) i j| ≤ c a * 1 :=
        mul_le_mul_of_nonneg_left (abs_apply_sub_one_apply_le hH i j) hca
    _ = c a := mul_one _

/-- The Abel resolvent `u • (1 - (1 - u) • P)⁻¹` is row-stochastic for `u` near `0⁺`. -/
private theorem eventually_resolvent_mem (hP : P ∈ rowStochastic ℝ S) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u ∧ u ≤ 1 ∧
      u • (1 - (1 - u) • P)⁻¹ ∈ rowStochastic ℝ S := by
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with u hu
  exact ⟨hu.1, hu.2, smul_inv_one_sub_smul_mem_rowStochastic hP hu.1 hu.2⟩

/-- **Abel means of a probability vector.** If `P` is row-stochastic, `0 < u ≤ 1` and `v` is a
probability vector (`v ≥ 0` and `∑ i, v i = 1`), then so is `v ᵥ* (u • (1 - (1 - u) • P)⁻¹)`: its
entries are nonnegative and sum to `1`.

Source: derived here, from `smul_inv_one_sub_smul_mem_rowStochastic`, as a row-stochastic matrix
maps probability vectors to probability vectors (Mathlib's `nonneg_vecMul_of_mem_rowStochastic`
and `vecMul_dotProduct_one_eq_one_rowStochastic`). -/
theorem vecMul_smul_inv_one_sub_smul_nonneg_and_sum_eq_one (hP : P ∈ rowStochastic ℝ S) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) {v : S → ℝ} (hv0 : ∀ i, 0 ≤ v i) (hv1 : ∑ i, v i = 1) :
    (∀ j, 0 ≤ (v ᵥ* (u • (1 - (1 - u) • P)⁻¹)) j) ∧
      ∑ j, (v ᵥ* (u • (1 - (1 - u) • P)⁻¹)) j = 1 := by
  have hR := smul_inv_one_sub_smul_mem_rowStochastic hP hu0 hu1
  refine ⟨nonneg_vecMul_of_mem_rowStochastic hR hv0, ?_⟩
  have h1 : v ⬝ᵥ 1 = 1 := by simpa [dotProduct] using hv1
  simpa [dotProduct] using vecMul_dotProduct_one_eq_one_rowStochastic hR h1

/-- **Asymptotically invariant stochastic matrices tend to the stationary rows.** Let `P` be a
square real matrix on a finite type `S` whose only stationary distribution is `π`: every
`w : S → ℝ` with `w ≥ 0`, `∑ i, w i = 1` and `w ᵥ* P = w` equals `π`. Let `l` be a filter on a type
`α` and `C : α → Matrix S S ℝ` such that `C a` is row-stochastic eventually along `l` and
`C a * P - C a → 0` along `l`. Then `C a` tends along `l` to the matrix all of whose rows are `π`.
`P` need not be stochastic.

Source: derived here, by compactness: each cluster point `L` of `C` along `l` is row-stochastic
(`isCompact_rowStochastic`) and satisfies `L * P = L`, so each row of `L` is a stationary
distribution, hence `π`. -/
theorem tendsto_of_tendsto_mul_sub {α : Type*} {l : Filter α} {C : α → Matrix S S ℝ}
    {π : S → ℝ} (huniq : ∀ w : S → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → w ᵥ* P = w → w = π)
    (hC : ∀ᶠ a in l, C a ∈ rowStochastic ℝ S) (hg : Tendsto (fun a => C a * P - C a) l (𝓝 0)) :
    Tendsto C l (𝓝 (of fun _ j => π j)) := by
  refine isCompact_rowStochastic.tendsto_nhds_of_unique_mapClusterPt hC fun L hL hcl => ?_
  have hcont : Continuous fun M : Matrix S S ℝ => M * P - M :=
    (continuous_id.matrix_mul continuous_const).sub continuous_id
  have hLP : L * P - L = 0 :=
    eq_of_mapClusterPt_of_tendsto
      (hcl.continuousAt_comp (f := fun M : Matrix S S ℝ => M * P - M) hcont.continuousAt) hg
  have hrow : ∀ i, L i = π := by
    intro i
    refine huniq (L i) (fun j => nonneg_of_mem_rowStochastic hL)
      (sum_row_of_mem_rowStochastic hL i) ?_
    ext j
    simpa [vecMul, dotProduct, Matrix.mul_apply] using
      congrFun (congrFun (sub_eq_zero.1 hLP) i) j
  ext i j
  simp [hrow i]

/-- **Abel limit of a stochastic matrix with a unique stationary distribution.** Let `P` be
row-stochastic and suppose that `π` is its only stationary distribution: every `w ≥ 0` with
`∑ i, w i = 1` and `w ᵥ* P = w` equals `π`. Then the Abel resolvent `u • (1 - (1 - u) • P)⁻¹`
tends, as `u → 0⁺`, to the matrix all of whose rows are `π`. No aperiodicity is assumed.

Source: derived here, from `tendsto_of_tendsto_mul_sub`: for `0 < u ≤ 1` the Abel resolvent `R`
is row-stochastic, and `R * P - R = u • (R * P - 1)` tends to `0`, so each cluster point `L` of `R`
satisfies `L * P = L` and each row of `L` is a stationary distribution, hence `π`. -/
theorem tendsto_smul_inv_one_sub_smul_nhdsGT_zero (hP : P ∈ rowStochastic ℝ S) {π : S → ℝ}
    (huniq : ∀ w : S → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → w ᵥ* P = w → w = π) :
    Tendsto (fun u : ℝ => u • (1 - (1 - u) • P)⁻¹) (𝓝[>] 0) (𝓝 (of fun _ j => π j)) := by
  have hev := eventually_resolvent_mem hP
  refine tendsto_of_tendsto_mul_sub huniq (hev.mono fun u hu => hu.2.2) ?_
  refine tendsto_sub_of_eq_smul (H := fun u => (u • (1 - (1 - u) • P)⁻¹) * P)
    (c := fun u => u) (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) ?_
  filter_upwards [hev] with u ⟨hu0, hu1, hR⟩
  refine ⟨hu0.le, mul_mem hR hP, ?_⟩
  have h := resolvent_eq_right hP hu0 hu1
  linear_combination (norm := module) (-1 : ℝ) • h

/-- **Unique stationary vector of a stochastic matrix with a state reachable from all.** Let `P`
be row-stochastic and `r` a state reached from every state with positive probability: for every
state `i` there is `n` with `0 < (P ^ n) i r`. Any two vectors `w`, `w'` of total mass `1` with
`w ᵥ* P = w` and `w' ᵥ* P = w'` are equal; they need not be nonnegative.

Source: derived here: a cluster point `L` of the Abel resolvent at `0⁺` has `P * L = L`, so its
columns are harmonic and hence constant (`eq_of_mulVec_eq_self_of_reachable`), and
`w = w ᵥ* L` is the common row of `L`. Compare Levin, Peres and Wilmer, Corollary 1.17, for
irreducible chains. -/
theorem eq_of_vecMul_eq_self_of_reachable (hP : P ∈ rowStochastic ℝ S) {r : S}
    (hr : ∀ i, ∃ n, 0 < (P ^ n) i r) {w w' : S → ℝ}
    (hw : w ᵥ* P = w) (hw1 : ∑ i, w i = 1) (hw' : w' ᵥ* P = w') (hw1' : ∑ i, w' i = 1) :
    w = w' := by
  have hev := eventually_resolvent_mem hP
  obtain ⟨L, -, hcl⟩ := isCompact_rowStochastic.exists_mapClusterPt
    (f := 𝓝[>] (0 : ℝ)) (u := fun u : ℝ => u • (1 - (1 - u) • P)⁻¹)
    (le_principal_iff.2 (mem_map.2 (hev.mono fun u hu => hu.2.2)))
  have hg : Tendsto (fun u : ℝ => P * (u • (1 - (1 - u) • P)⁻¹) - u • (1 - (1 - u) • P)⁻¹)
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_sub_of_eq_smul (H := fun u => P * (u • (1 - (1 - u) • P)⁻¹))
      (c := fun u => u) (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) ?_
    filter_upwards [hev] with u ⟨hu0, hu1, hR⟩
    refine ⟨hu0.le, mul_mem hP hR, ?_⟩
    have h := resolvent_eq_left hP hu0 hu1
    linear_combination (norm := module) (-1 : ℝ) • h
  have hcont : Continuous fun M : Matrix S S ℝ => P * M - M :=
    (continuous_const.matrix_mul continuous_id).sub continuous_id
  have hPL : P * L - L = 0 :=
    eq_of_mapClusterPt_of_tendsto
      (hcl.continuousAt_comp (f := fun M : Matrix S S ℝ => P * M - M) hcont.continuousAt) hg
  have hcol : ∀ i k, L i k = L r k := fun i k =>
    eq_of_mulVec_eq_self_of_reachable hP hr (h := fun i => L i k) (by
      ext a
      simpa [mulVec, dotProduct, Matrix.mul_apply] using
        congrFun (congrFun (sub_eq_zero.1 hPL) a) k) i
  have key : ∀ v : S → ℝ, v ᵥ* P = v → ∑ i, v i = 1 → v = L r := by
    intro v hv hv1
    have ht : Tendsto (fun u : ℝ => v ᵥ* (u • (1 - (1 - u) • P)⁻¹)) (𝓝[>] 0) (𝓝 v) :=
      tendsto_const_nhds.congr' (hev.mono fun u hu =>
        (vecMul_smul_inv_one_sub_smul_eq_self hP hu.1 hu.2.1 hv).symm)
    have hvL : v ᵥ* L = v := eq_of_mapClusterPt_of_tendsto
      (hcl.continuousAt_comp (f := fun M : Matrix S S ℝ => v ᵥ* M)
        (continuous_const.matrix_vecMul continuous_id).continuousAt) ht
    ext k
    rw [← hvL]
    simp only [vecMul, dotProduct]
    simp_rw [hcol _ k]
    rw [← Finset.sum_mul, hv1, one_mul]
  rw [key w hw hw1, key w' hw' hw1']

/-- **Unique stationary distribution of a stochastic matrix with a state reachable from all.**
Let `P` be row-stochastic and `r` a state reached from every state with positive probability: for
every state `i` there is `n` with `0 < (P ^ n) i r`. Then `P` has exactly one stationary
distribution: one `π` with `π ≥ 0`, `∑ i, π i = 1` and `π ᵥ* P = π`.

Source: existence is `MathlibExt.Probability.FiniteMarkovChainConvergence.exists_stationary`;
uniqueness is `eq_of_vecMul_eq_self_of_reachable`. Compare Levin, Peres and Wilmer,
Corollary 1.17, for irreducible chains, and
`MathlibExt.Probability.FiniteMarkovChainConvergence.stationary_unique`, for primitive ones. -/
theorem existsUnique_stationary_of_reachable (hP : P ∈ rowStochastic ℝ S) {r : S}
    (hr : ∀ i, ∃ n, 0 < (P ^ n) i r) :
    ∃! π : S → ℝ, (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 ∧ π ᵥ* P = π := by
  have : Nonempty S := ⟨r⟩
  obtain ⟨π, hπ0, hπ1, hπP⟩ :=
    MathlibExt.Probability.FiniteMarkovChainConvergence.exists_stationary hP
  exact ⟨π, ⟨hπ0, hπ1, hπP⟩, fun w hw =>
    eq_of_vecMul_eq_self_of_reachable hP hr hw.2.2 hw.2.1 hπP hπ1⟩

/-- **Abel resolvent of a stochastic matrix as `u → 1`.** If `P` is row-stochastic, the Abel
resolvent `u • (1 - (1 - u) • P)⁻¹` tends to the identity matrix as `u → 1` with `u ≤ 1`.

Source: derived here, from `R - 1 = (1 - u) • (P * R - 1)` for the Abel resolvent `R`. -/
theorem tendsto_smul_inv_one_sub_smul_nhdsLE_one (hP : P ∈ rowStochastic ℝ S) :
    Tendsto (fun u : ℝ => u • (1 - (1 - u) • P)⁻¹) (𝓝[≤] 1) (𝓝 1) := by
  have hc : Tendsto (fun u : ℝ => 1 - u) (𝓝[≤] 1) (𝓝 0) := by
    have h : Tendsto (fun u : ℝ => 1 - u) (𝓝 1) (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub tendsto_id
    rw [sub_self] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  rw [← tendsto_sub_nhds_zero_iff]
  refine tendsto_sub_of_eq_smul (H := fun u => P * (u • (1 - (1 - u) • P)⁻¹)) hc ?_
  filter_upwards [Ioc_mem_nhdsLE (zero_lt_one' ℝ)] with u hu
  refine ⟨by linarith [hu.2], mul_mem hP (smul_inv_one_sub_smul_mem_rowStochastic hP hu.1 hu.2),
    ?_⟩
  have h := resolvent_eq_left hP hu.1 hu.2
  linear_combination (norm := module) h

end MathlibExt.Probability.AbelResolvent
