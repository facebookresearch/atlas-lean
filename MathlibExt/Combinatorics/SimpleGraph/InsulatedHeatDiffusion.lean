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
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecificLimits.Basic
import MathlibExt.Probability.MarkovChain.GraphWalk

/-!
# The insulated heat diffusion matrix of a graph

Let `G` be a finite simple graph, `W` its normalized adjacency matrix, with `W i j = 1 / deg j`
when `i` and `j` are adjacent and `0` otherwise, and `β ∈ (0, 1]` an insulating parameter. The
insulated heat diffusion matrix is `F = β (I - (1 - β) W)⁻¹`. When `G` has no isolated vertex,
`I - (1 - β) W` is invertible and `F = β ∑ₜ (1 - β) ^ t W ^ t`; `F` is nonnegative with column
sums `1`; `F i j` is the probability that a random walk from `j`, which at each step stops with
probability `β` and otherwise moves to a uniformly chosen neighbour, stops at `i`;
`F i j deg j = F j i deg i`; and column `j` of `F` is the heat at equilibrium of a unit heat
source at `j`, the unique solution `x` of `x = β e_j + (1 - β) W x`. For a score vector `h`, the
exchanged heat matrix `E = F D_h`, with `D_h` the diagonal matrix of `h`, has as its column `j` the
heat at equilibrium of the heat `h j` placed on `j`, and need not be symmetric.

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
* `SimpleGraph.insulatedHeatDiffusionMatrix_mul_diagonal_equilibrium`: for a vector `h`, column
  `j` of the exchanged heat matrix `E = F D_h` is the equilibrium of the heat `h j` placed on `j`,
  the unique solution `x` of `x = β h_j e_j + (1 - β) W x`. It follows from the unit-source case by
  linearity and the invertibility of `I - (1 - β) W`.
* `SimpleGraph.exists_not_isSymm_insulatedHeatDiffusionMatrix_mul_diagonal`: `E` need not be
  symmetric. The example is derived here: on the complete graph on two vertices with
  `β = 1 / 2`, `F` has columns `(2 / 3, 1 / 3)` and `(1 / 3, 2 / 3)`, by the unit-source
  equilibrium equation, so for the scores `h = (2, 1)` the entries `E 0 1 = 1 / 3` and
  `E 1 0 = 2 / 3` differ, although `F` itself is symmetric there.

## References

* M. D. M. Leiserson, F. Vandin, H.-T. Wu, J. R. Dobson, J. V. Eldridge, et al., "Pan-cancer
  network analysis identifies combinations of rare somatic mutations across pathways and protein
  complexes", *Nature Genetics* 47(2) (2015), 106–114, Online Methods, "HotNet2", paragraphs
  "Heat Diffusion" and "Exchanged heat matrix". https://doi.org/10.1038/ng.3168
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
private lemma normAdj_eq_transpose : normAdj G = G.simpleWalkMatrixᵀ := by
  ext i j; simp [normAdj, simpleWalkMatrix, G.adj_comm]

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
  obtain ⟨hrow, hbalance⟩ := G.simpleWalkMatrix_stochastic_balance hG
  have hW : normAdj G ∈ colStochastic ℝ V := by
    rw [normAdj_eq_transpose, transpose_mem_colStochastic_iff_mem_rowStochastic]; exact hrow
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
    change normAdj G i j * _ = normAdj G j i * _
    rw [normAdj_eq_transpose]; simpa only [transpose_apply, mul_comm] using hbalance j i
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

/-- **Exchanged heat is the heat at equilibrium of a scaled heat source.** Let `G` be a finite
simple graph with no isolated vertices (`0 < deg v` for every `v`), let `W i j = 1 / deg j` for
adjacent `i` and `j` and `W i j = 0` otherwise, let `0 < β ≤ 1`, let
`F = β (I - (1 - β) W)⁻¹`, and let `h` be a real vector. The exchanged heat matrix `E = F D_h`,
where `D_h` is the diagonal matrix of `h`, has entries `E i j = F i j * h j`. For every `j`, its
column `(E i j)ᵢ` is the heat at equilibrium when heat `h j` is placed on `j`: the unique vector
`x` with `x = β h_j e_j + (1 - β) W x`, in which each vertex `k` passes the fraction `1 - β` of
its heat `x k` to its neighbours in equal shares.

Source: M. D. M. Leiserson, F. Vandin, H.-T. Wu, J. R. Dobson, J. V. Eldridge, et al., "Pan-cancer
network analysis identifies combinations of rare somatic mutations across pathways and protein
complexes", *Nature Genetics* 47(2) (2015), 106–114, Online Methods, "HotNet2", paragraph
"Exchanged heat matrix" (`E = F D_h`, and `E(i, j) = F(i, j) h(j)` is the amount of heat that
diffuses from `j` to `i` when heat `h(j)` is placed on `j`), with the equilibrium of the insulated
heat diffusion process from the paragraph "Heat Diffusion". https://doi.org/10.1038/ng.3168 -/
theorem insulatedHeatDiffusionMatrix_mul_diagonal_equilibrium (hG : ∀ v, 0 < G.degree v)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (h : V → ℝ) :
    let W : Matrix V V ℝ := Matrix.of fun i j ↦ if G.Adj i j then (G.degree j : ℝ)⁻¹ else 0
    ∀ j (x : V → ℝ), x = (β * h j) • Pi.single j 1 + (1 - β) • (W *ᵥ x) ↔
      x = fun i ↦ (G.insulatedHeatDiffusionMatrix β * diagonal h) i j := by
  intro W j x
  obtain ⟨⟨hunit, -⟩, -, -, -, hunitSource⟩ := G.insulatedHeatDiffusionMatrix_spec hG hβ₀ hβ₁
  set F := G.insulatedHeatDiffusionMatrix β
  set M : Matrix V V ℝ := 1 - (1 - β) • W with hM
  -- A vector solves `x = a e_j + (1 - β) W x` exactly when `M x = a e_j`.
  have hkey (a : ℝ) (y : V → ℝ) :
      y = a • Pi.single j 1 + (1 - β) • (W *ᵥ y) ↔ M *ᵥ y = a • Pi.single j 1 := by
    rw [hM, sub_mulVec, one_mulVec, smul_mulVec]
    constructor <;> intro hy
    · nth_rewrite 1 [hy]; abel
    · rw [← hy]; abel
  have hcol : (fun i ↦ (F * diagonal h) i j) = h j • fun i ↦ F i j := by
    funext i
    simp [mul_diagonal, mul_comm]
  have hF : M *ᵥ (fun i ↦ F i j) = β • Pi.single j 1 :=
    (hkey β _).1 ((hunitSource j _).2 rfl)
  have hinj : Function.Injective M.mulVec := Matrix.mulVec_injective_iff_isUnit.2 hunit
  rw [hkey, hcol]
  constructor
  · intro hx
    refine hinj ?_
    rw [hx, mulVec_smul, hF, smul_smul, mul_comm]
  · intro hx
    rw [hx, mulVec_smul, hF, smul_smul, mul_comm]

/-- **The exchanged heat matrix is in general not symmetric.** There are a simple graph `G` on two
vertices with no isolated vertices, an insulating parameter `0 < β ≤ 1` and nonnegative scores
`h` such that the exchanged heat matrix `E = F D_h` is not symmetric, where
`F = β (I - (1 - β) W)⁻¹` is the insulated heat diffusion matrix of `G` and `D_h` is the diagonal
matrix of `h`.

Source: M. D. M. Leiserson, F. Vandin, H.-T. Wu, J. R. Dobson, J. V. Eldridge, et al., "Pan-cancer
network analysis identifies combinations of rare somatic mutations across pathways and protein
complexes", *Nature Genetics* 47(2) (2015), 106–114, Online Methods, "HotNet2", paragraph
"Exchanged heat matrix" ("the similarity `E(i, j)` is also not symmetric").
https://doi.org/10.1038/ng.3168 -/
theorem exists_not_isSymm_insulatedHeatDiffusionMatrix_mul_diagonal :
    ∃ (G : SimpleGraph (Fin 2)) (_ : DecidableRel G.Adj) (β : ℝ) (h : Fin 2 → ℝ),
      (∀ v, 0 < G.degree v) ∧ 0 < β ∧ β ≤ 1 ∧ (∀ i, 0 ≤ h i) ∧
        ¬ (G.insulatedHeatDiffusionMatrix β * diagonal h).IsSymm := by
  -- The complete graph on two vertices, with `β = 1 / 2` and scores `h = (2, 1)`.
  have hdeg : ∀ v, (⊤ : SimpleGraph (Fin 2)).degree v = 1 := by decide
  have hpos : ∀ v, 0 < (⊤ : SimpleGraph (Fin 2)).degree v := fun v ↦ by rw [hdeg]; norm_num
  have hspec := (⊤ : SimpleGraph (Fin 2)).insulatedHeatDiffusionMatrix_spec hpos
    (β := 1 / 2) (by norm_num) (by norm_num)
  set F := (⊤ : SimpleGraph (Fin 2)).insulatedHeatDiffusionMatrix (1 / 2)
  -- Column `0` of `F` is `(2 / 3, 1 / 3)` and column `1` is `(1 / 3, 2 / 3)`.
  have hcol0 : (![2 / 3, 1 / 3] : Fin 2 → ℝ) = fun i ↦ F i 0 := by
    refine (hspec.2.2.2.2 0 _).1 ?_
    funext i
    fin_cases i <;> simp [hdeg, Matrix.vecHead, Matrix.vecTail] <;> norm_num
  have hcol1 : (![1 / 3, 2 / 3] : Fin 2 → ℝ) = fun i ↦ F i 1 := by
    refine (hspec.2.2.2.2 1 _).1 ?_
    funext i
    fin_cases i <;> simp [hdeg, Matrix.vecHead, Matrix.vecTail] <;> norm_num
  have h10 : F 1 0 = 1 / 3 := by simpa using (congrFun hcol0 1).symm
  have h01 : F 0 1 = 1 / 3 := by simpa using (congrFun hcol1 0).symm
  refine ⟨⊤, inferInstance, 1 / 2, ![2, 1], hpos, by norm_num, by norm_num, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · intro hsymm
    have := congrFun (congrFun hsymm 0) 1
    rw [transpose_apply, mul_diagonal, mul_diagonal] at this
    change F 1 0 * ![2, 1] 0 = F 0 1 * ![2, 1] 1 at this
    rw [h10, h01] at this
    norm_num at this

end SimpleGraph
