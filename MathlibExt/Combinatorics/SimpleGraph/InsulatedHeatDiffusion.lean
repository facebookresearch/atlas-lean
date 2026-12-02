/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The insulated heat diffusion matrix of a graph

Let `G` be a finite simple graph, `W` its normalized adjacency matrix, with `W i j = 1 / deg j`
when `i` and `j` are adjacent and `0` otherwise, and `β ∈ (0, 1]` an insulating parameter. The
insulated heat diffusion matrix is `F = β (I - (1 - β) W)⁻¹`. When `G` has no isolated vertex,
`I - (1 - β) W` is invertible and `F = β ∑ₜ (1 - β) ^ t W ^ t`; `F` is nonnegative with column
sums `1`; `F i j` is the probability that a random walk from `j`, which at each step stops with
probability `β` and otherwise moves to a uniformly chosen neighbour, stops at `i`;
`F i j deg j = F j i deg i`; and column `j` of `F` is the heat at equilibrium of a unit heat
source at `j`, the unique solution `x` of `x = β e_j + (1 - β) W x`.

The walk is the absorbing Markov chain on `V ⊕ V`, a walking copy `inl v` and a stopped copy
`inr v` of each vertex, with the column-stochastic transition matrix
`K = fromBlocks ((1 - β) W) 0 (β I) 1`; the probability that it is stopped at `i` after `t` steps
from `inl j` is `(K ^ t) (inr i) (inl j) = β ∑_{s < t} (1 - β) ^ s (W ^ s) i j`, and its limit,
the probability of stopping at `i`, is `F i j`.

## Main results

* `SimpleGraph.insulatedHeatDiffusionMatrix`: the matrix `β (I - (1 - β) W)⁻¹`.
* `SimpleGraph.insulatedHeatDiffusionMatrix_spec`: for a graph without isolated vertices and
  `0 < β ≤ 1`, the invertibility and the Neumann series; nonnegativity and unit column sums; the
  random walk with restart; the identity `F i j deg j = F j i deg i`, with `F i j = F j i`
  exactly when `F i j = 0` or `deg i = deg j`; and the equilibrium equation of a unit heat source.

## References

* M. D. M. Leiserson, F. Vandin, H.-T. Wu, J. R. Dobson, J. V. Eldridge, et al., "Pan-cancer
  network analysis identifies combinations of rare somatic mutations across pathways and protein
  complexes", *Nature Genetics* 47(2) (2015), 106–114, Online Methods, "HotNet2", paragraph
  "Heat Diffusion". https://doi.org/10.1038/ng.3168
* F. Chung, "The heat kernel as the pagerank of a graph", *Proceedings of the National Academy of
  Sciences* 104(50) (2007), 19735–19740, https://doi.org/10.1073/pnas.0708838104, and P. Berkhin,
  "Bookmark-coloring algorithm for personalized PageRank computing", *Internet Mathematics* 3(1)
  (2006), 41–62, https://doi.org/10.1080/15427951.2006.10129116: the two works Leiserson et al.
  credit for the insulated diffusion process.
-/

@[expose] public section

open Filter Finset Matrix Topology

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Insulated heat diffusion matrix.** For a finite simple graph `G` and an insulating parameter
`β`, the matrix `F = β (I - (1 - β) W)⁻¹`, where `W` is the normalized adjacency matrix of `G`:
`W i j = 1 / deg j` when `i` and `j` are adjacent, and `W i j = 0` otherwise. The inverse is
`Matrix.inv`, which is `0` for a singular matrix. For a graph without isolated vertices and
`0 < β ≤ 1`, `SimpleGraph.insulatedHeatDiffusionMatrix_spec` proves that `I - (1 - β) W` is
invertible, the Neumann series, nonnegativity and unit column sums, the random walk with restart,
the identity `F i j deg j = F j i deg i` and the equilibrium equation of a unit heat source
(Leiserson et al., *Nature Genetics* 47(2) (2015), Online Methods, "HotNet2", paragraph
"Heat Diffusion"). -/
noncomputable def insulatedHeatDiffusionMatrix (β : ℝ) : Matrix V V ℝ :=
  β • (1 - (1 - β) • Matrix.of fun i j ↦ if G.Adj i j then (G.degree j : ℝ)⁻¹ else 0)⁻¹

/-- The normalized adjacency matrix `W i j = [i ∼ j] / deg j`. -/
private noncomputable abbrev normAdj : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if G.Adj i j then (G.degree j : ℝ)⁻¹ else 0

omit [DecidableEq V] in
/-- Detailed balance of `W` with respect to the degrees: both sides are `[i ∼ j]`. -/
private theorem normAdj_mul_degree (i j : V) :
    normAdj G i j * G.degree j = normAdj G j i * G.degree i := by
  by_cases h : G.Adj i j
  · have hj : (G.degree j : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 ((G.degree_pos_iff_exists_adj j).2 ⟨i, h.symm⟩).ne'
    have hi : (G.degree i : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 ((G.degree_pos_iff_exists_adj i).2 ⟨j, h⟩).ne'
    simp [h, h.symm, hi, hj]
  · have h' : ¬ G.Adj j i := fun h' ↦ h h'.symm
    simp [h, h']

/-- Without isolated vertices, `W` is column-stochastic. -/
private theorem normAdj_mem_colStochastic (hG : ∀ v, 0 < G.degree v) :
    normAdj G ∈ colStochastic ℝ V := by
  rw [mem_colStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · simp only [of_apply]
    split_ifs <;> positivity
  · have hcard : (univ.filter fun i ↦ G.Adj i j).card = G.degree j := by
      rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
      simp [G.adj_comm]
    simp only [of_apply, sum_ite, sum_const_zero, add_zero, sum_const, hcard, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (hG j).ne')

/-- The powers of the absorbing chain: the walking block is `A ^ t`, and the block from walking
to stopped is `β ∑_{s < t} A ^ s`. -/
private theorem fromBlocks_pow (A : Matrix V V ℝ) (β : ℝ) (t : ℕ) :
    fromBlocks A 0 (β • 1) 1 ^ t =
      fromBlocks (A ^ t) 0 (β • ∑ s ∈ range t, A ^ s) (1 : Matrix V V ℝ) := by
  induction t with
  | zero => simp [fromBlocks_one]
  | succ t ih =>
    rw [pow_succ', ih, fromBlocks_multiply, sum_range_succ, pow_succ']
    simp [smul_add, add_comm]

/-- **Insulated heat diffusion matrix: Neumann series, column sums, random walk with restart,
detailed balance and equilibrium.** Let `G` be a finite simple graph with no isolated vertices
(`0 < deg v` for every `v`), let `W i j = 1 / deg j` for adjacent `i` and `j` and `W i j = 0`
otherwise, let `0 < β ≤ 1`, and let `F = β (I - (1 - β) W)⁻¹`. Then:

1. `I - (1 - β) W` is invertible and `F = β ∑_{t ≥ 0} (1 - β) ^ t W ^ t`, a convergent series.
2. `F` is entrywise nonnegative and each column of `F` sums to `1`.
3. `F i j` is the probability that a random walk started at `j`, which at each step stops with
   probability `β` and otherwise moves to a uniformly chosen neighbour, stops at `i` (random walk
   with restart). On the states `V ⊕ V`, a walking copy `inl v` and a stopped copy `inr v` of each
   vertex, the matrix `K = fromBlocks ((1 - β) W) 0 (β I) 1` is column-stochastic, `K x y` being
   the probability of a step from `y` to `x`: from `inl v` to `inr v` with probability `β`, to
   `inl u` with probability `(1 - β) / deg v` for each neighbour `u` of `v`, and from `inr v` to
   itself with probability `1`. The probability `(K ^ t) (inr i) (inl j)` that the chain started
   at `inl j` has stopped at `i` within `t` steps tends to `F i j` as `t → ∞`.
4. `F i j deg j = F j i deg i` for all `i` and `j`; in particular `F` is in general not
   symmetric: `F i j = F j i` exactly when `F i j = 0` or `deg i = deg j`.
5. `F i j` is the heat on `i` at equilibrium when a unit heat source is placed on `j`: for every
   `j`, the column `(F i j)ᵢ` is the unique vector `x` with `x = β e_j + (1 - β) W x`, in which
   each vertex `k` passes the fraction `1 - β` of its heat `x k` to its neighbours in equal shares.

(Leiserson et al., *Nature Genetics* 47(2) (2015), Online Methods, "HotNet2", paragraph
"Heat Diffusion".) -/
theorem insulatedHeatDiffusionMatrix_spec (hG : ∀ v, 0 < G.degree v) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β ≤ 1) :
    let W : Matrix V V ℝ := Matrix.of fun i j ↦ if G.Adj i j then (G.degree j : ℝ)⁻¹ else 0
    let F := G.insulatedHeatDiffusionMatrix β
    let K : Matrix (V ⊕ V) (V ⊕ V) ℝ := fromBlocks ((1 - β) • W) 0 (β • 1) 1
    (IsUnit (1 - (1 - β) • W) ∧ HasSum (fun t : ℕ ↦ (β * (1 - β) ^ t) • W ^ t) F) ∧
    ((∀ i j, 0 ≤ F i j) ∧ ∀ j, ∑ i, F i j = 1) ∧
    (K ∈ colStochastic ℝ (V ⊕ V) ∧
      ∀ i j, Tendsto (fun t : ℕ ↦ (K ^ t) (.inr i) (.inl j)) atTop (𝓝 (F i j))) ∧
    ((∀ i j, F i j * G.degree j = F j i * G.degree i) ∧
      ∀ i j, F i j = F j i ↔ F i j = 0 ∨ G.degree i = G.degree j) ∧
    ∀ j (x : V → ℝ), x = β • Pi.single j 1 + (1 - β) • (W *ᵥ x) ↔ x = fun i ↦ F i j := by
  intro W F K
  change Matrix V V ℝ at W
  have hWdef : W = normAdj G := rfl
  have hW := normAdj_mem_colStochastic G hG
  rw [← hWdef] at hW
  set c : ℝ := 1 - β with hc
  have hc₀ : 0 ≤ c := by rw [hc]; linarith
  have hc₁ : c < 1 := by rw [hc]; linarith
  have hβc : β = 1 - c := by rw [hc]; ring
  -- The Neumann series of `c W`.
  have hpow (t : ℕ) : W ^ t ∈ colStochastic ℝ V := pow_mem hW t
  have hterm (t : ℕ) (i j : V) : ((c • W) ^ t) i j = c ^ t * (W ^ t) i j := by
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
  have hs : Summable fun t : ℕ ↦ (c • W) ^ t := by
    refine Pi.summable.2 fun i ↦ Pi.summable.2 fun j ↦ ?_
    refine (summable_geometric_of_lt_one hc₀ hc₁).of_nonneg_of_le (fun t ↦ ?_) (fun t ↦ ?_)
    · rw [hterm]
      exact mul_nonneg (pow_nonneg hc₀ t) (nonneg_of_mem_colStochastic (hpow t))
    · rw [hterm]
      exact mul_le_of_le_one_right (pow_nonneg hc₀ t) (le_one_of_mem_colStochastic (hpow t))
  set M : Matrix V V ℝ := 1 - c • W with hM
  have hMS : M * ∑' t, (c • W) ^ t = 1 := hs.one_sub_mul_tsum_pow
  have hMdet : IsUnit M.det := isUnit_det_of_right_inverse hMS
  have hMinv : M⁻¹ = ∑' t, (c • W) ^ t := inv_eq_right_inv hMS
  have hF : F = β • M⁻¹ := rfl
  have hsum : HasSum (fun t : ℕ ↦ (β * c ^ t) • W ^ t) F := by
    rw [hF, hMinv]
    convert hs.hasSum.const_smul β using 2 with t
    rw [smul_pow, smul_smul]
  have hentry (i j : V) : HasSum (fun t : ℕ ↦ β * c ^ t * (W ^ t) i j) (F i j) := by
    have := Pi.hasSum.1 (Pi.hasSum.1 hsum i) j
    simpa only [Matrix.smul_apply, smul_eq_mul] using this
  -- Clause 2.
  have hnonneg (i j : V) : 0 ≤ F i j :=
    (hentry i j).nonneg fun t ↦
      mul_nonneg (mul_nonneg hβ₀.le (pow_nonneg hc₀ t)) (nonneg_of_mem_colStochastic (hpow t))
  have hcol (j : V) : ∑ i, F i j = 1 := by
    have h1 : HasSum (fun t : ℕ ↦ ∑ i, β * c ^ t * (W ^ t) i j) (∑ i, F i j) :=
      hasSum_sum fun i _ ↦ hentry i j
    have h2 : HasSum (fun t : ℕ ↦ ∑ i, β * c ^ t * (W ^ t) i j) 1 := by
      have := (hasSum_geometric_of_lt_one hc₀ hc₁).mul_left β
      rw [← hβc, mul_inv_cancel₀ hβ₀.ne'] at this
      convert this using 2 with t
      rw [← mul_sum, sum_col_of_mem_colStochastic (hpow t), mul_one]
    exact h1.unique h2
  -- Clause 4.
  set D : Matrix V V ℝ := diagonal fun v ↦ (G.degree v : ℝ) with hD
  have hWD : W * D = D * Wᵀ := by
    ext i j
    rw [hD, mul_diagonal, diagonal_mul, transpose_apply, mul_comm (G.degree i : ℝ)]
    exact normAdj_mul_degree G i j
  have hMD : M * D = D * Mᵀ := by
    rw [hM, transpose_sub, transpose_one, transpose_smul, sub_mul, mul_sub, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm, hWD]
  have hMTdet : IsUnit Mᵀ.det := by rwa [det_transpose]
  have hFD : F * D = D * Fᵀ := by
    have hinv : M⁻¹ * D = D * Mᵀ⁻¹ := by
      calc M⁻¹ * D = M⁻¹ * (D * Mᵀ) * Mᵀ⁻¹ := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hMTdet, Matrix.mul_one]
        _ = M⁻¹ * (M * D) * Mᵀ⁻¹ := by rw [hMD]
        _ = D * Mᵀ⁻¹ := by rw [← Matrix.mul_assoc, nonsing_inv_mul M hMdet, Matrix.one_mul]
    rw [hF, smul_mul_assoc, hinv, transpose_smul, mul_smul_comm, transpose_nonsing_inv]
  have hbal (i j : V) : F i j * G.degree j = F j i * G.degree i := by
    have := congrFun (congrFun hFD i) j
    rwa [hD, mul_diagonal, diagonal_mul, transpose_apply, mul_comm (G.degree i : ℝ)] at this
  refine ⟨⟨(isUnit_iff_isUnit_det M).2 hMdet, hsum⟩, ⟨hnonneg, hcol⟩, ⟨?_, ?_⟩, ⟨hbal, ?_⟩, ?_⟩
  -- Clause 3: the chain is column-stochastic.
  · simp only [K]
    rw [mem_colStochastic_iff_sum]
    refine ⟨fun x y ↦ ?_, fun y ↦ ?_⟩
    · rcases x with i | i <;> rcases y with j | j
      · exact mul_nonneg hc₀ (nonneg_of_mem_colStochastic hW)
      · exact le_rfl
      · simp only [fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
        split_ifs <;> linarith
      · simp only [fromBlocks_apply₂₂, Matrix.one_apply]
        split_ifs <;> norm_num
    · rcases y with j | j
      · simp only [Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₁,
          Matrix.smul_apply, smul_eq_mul, ← mul_sum, sum_col_of_mem_colStochastic hW,
          Matrix.one_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
        ring
      · simp [Fintype.sum_sum_type, Matrix.one_apply]
  -- Clause 3: the absorption probability.
  · intro i j
    have hlim : Tendsto (fun t : ℕ ↦ ∑ s ∈ range t, (β * c ^ s) • W ^ s) atTop (𝓝 F) :=
      hsum.tendsto_sum_nat
    have hlim' := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim i) j
    refine hlim'.congr fun t ↦ ?_
    simp only [K, fromBlocks_pow, fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul]
    rw [← hc]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_sum, hterm, mul_assoc]
  -- Clause 4: symmetry exactly when the entry vanishes or the degrees agree.
  · intro i j
    have hi : (G.degree i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hG i).ne'
    constructor
    · intro h
      by_cases h0 : F i j = 0
      · exact Or.inl h0
      · right
        have := hbal i j
        rw [← h] at this
        exact_mod_cast (mul_left_cancel₀ h0 this).symm
    · rintro (h0 | hd)
      · have := hbal i j
        rw [h0, zero_mul] at this
        rw [h0, eq_comm]
        exact (mul_eq_zero.1 this.symm).resolve_right hi
      · have := hbal i j
        rw [hd] at this
        exact mul_right_cancel₀ (Nat.cast_ne_zero.2 (hd ▸ (hG i)).ne') this
  -- Clause 5: the equilibrium of a unit heat source.
  · intro j x
    have hcolF : (fun i ↦ F i j) = F *ᵥ Pi.single j 1 := by
      rw [mulVec_single_one]; rfl
    have hkey : x = β • Pi.single j 1 + c • (W *ᵥ x) ↔ M *ᵥ x = β • Pi.single j 1 := by
      rw [hM, sub_mulVec, one_mulVec, smul_mulVec]
      constructor <;> intro h
      · nth_rewrite 1 [h]; abel
      · rw [← h]; abel
    rw [hkey, hcolF, hF, smul_mulVec]
    constructor
    · intro h
      rw [← mulVec_smul, ← h, mulVec_mulVec, nonsing_inv_mul M hMdet, one_mulVec]
    · intro h
      rw [h, mulVec_smul, mulVec_mulVec, mul_nonsing_inv M hMdet, one_mulVec]

end SimpleGraph
