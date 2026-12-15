/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.MultilayerPageRank
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Module

/-!
# Additive decomposition of multilayer versatility

The decomposability theorem for the MultiCens centrality measures on a
multilayer network with `L` layers over `n` genes: versatility splits into
local and global centrality, the layer-specific centralities sum to the global
ones, and the query-set centralities sum over partitions of a layer's nodes.

Every centrality is a solution of an affine fixed-point equation `y = p • (B *ᵥ y) + c` with a
nonnegative matrix `B` bounded entrywise by `A + C`. Two solutions of the same equation agree:
their difference `d` satisfies `|d| ≤ p • ((A + C) *ᵥ |d|)` entrywise, and the powers of
`p • (A + C)` tend to zero because its spectral radius, which equals its Gelfand radius, is
below one. Each identity then follows by checking that both sides solve one equation.
-/

@[expose] public section

namespace WantedExt.Biology.MultilayerDecomposabilityWanted

open WantedExt.Biology.MultilayerPageRankWanted

open scoped Topology Matrix ENNReal BigOperators

section Uniqueness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.Operator in
/-- The complexification of real matrices preserves the `ℓ^∞` operator norm. -/
private lemma norm_map_ofReal (M : Matrix ι ι ℝ) :
    ‖M.map (algebraMap ℝ ℂ)‖ = ‖M‖ := by
  simp [Matrix.linfty_opNorm_def, Matrix.map_apply]

open scoped Matrix.Norms.Operator in
/-- If the spectral radius of a real matrix is below one, so is its Gelfand radius for the
`ℓ^∞` operator norm. -/
private lemma gelfandRadius_lt_one (M : Matrix ι ι ℝ) (hρ : matrixSpectralRadius M < 1) :
    gelfandRadius M < 1 := by
  have hiso : Isometry ((algebraMap ℝ ℂ).mapMatrix : Matrix ι ι ℝ →+* Matrix ι ι ℂ) :=
    AddMonoidHomClass.isometry_of_norm _ fun M => norm_map_ofReal M
  have hg : gelfandRadius (M.map (algebraMap ℝ ℂ)) = gelfandRadius M :=
    hiso.gelfandRadius_map M
  by_cases hι : IsEmpty ι
  · have : M = 0 := Subsingleton.elim _ _
    simp [this, gelfandRadius_zero]
  have : Nonempty ι := not_isEmpty_iff.mp hι
  have hspec := spectrum.spectralRadius_eq_gelfandRadius (M.map (algebraMap ℝ ℂ))
  unfold matrixSpectralRadius at hρ
  rw [hspec, hg] at hρ
  have h0 := gelfandRadius_nonneg M
  rwa [ENNReal.ofReal_lt_one] at hρ

open scoped Matrix.Norms.Operator in
/-- A vector dominated entrywise in absolute value by its image under a nonnegative matrix of
spectral radius below one is zero. -/
private lemma eq_zero_of_abs_le_mulVec (M : Matrix ι ι ℝ) (hM : ∀ x y, 0 ≤ M x y)
    (hρ : matrixSpectralRadius M < 1) (d : ι → ℝ)
    (hd : ∀ x, |d x| ≤ (M *ᵥ fun y => |d y|) x) : d = 0 := by
  set a : ι → ℝ := fun y => |d y| with ha
  have hmono : ∀ u v : ι → ℝ, (∀ y, u y ≤ v y) → ∀ x, (M *ᵥ u) x ≤ (M *ᵥ v) x := by
    intro u v huv x
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (huv y) (hM x y)
  have hpow : ∀ k : ℕ, ∀ x, a x ≤ ((M ^ k) *ᵥ a) x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      calc a x ≤ (M *ᵥ a) x := hd x
        _ ≤ (M *ᵥ ((M ^ k) *ᵥ a)) x := hmono _ _ ih x
        _ = ((M ^ (k + 1)) *ᵥ a) x := by
          rw [Matrix.mulVec_mulVec, ← pow_succ']
  obtain ⟨r, hr1, hr⟩ := exists_between (gelfandRadius_lt_one M hρ)
  obtain ⟨K, -, hK⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt M hr1
  have hr0 : 0 ≤ r := (gelfandRadius_nonneg M).trans hr1.le
  funext x
  have hbound : ∀ k : ℕ, |d x| ≤ K * r ^ k * ‖a‖ := by
    intro k
    calc |d x| = a x := rfl
      _ ≤ ((M ^ k) *ᵥ a) x := hpow k x
      _ ≤ ‖(M ^ k) *ᵥ a‖ := (le_abs_self _).trans (by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm ((M ^ k) *ᵥ a) x)
      _ ≤ ‖M ^ k‖ * ‖a‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ K * r ^ k * ‖a‖ := mul_le_mul_of_nonneg_right (hK k) (norm_nonneg _)
  have hlim : Filter.Tendsto (fun k : ℕ => K * r ^ k * ‖a‖) Filter.atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).const_mul K
    simpa using this.mul_const ‖a‖
  have : |d x| ≤ 0 := ge_of_tendsto' hlim hbound
  simpa using abs_nonpos_iff.mp this

/-- Two solutions of an affine fixed-point equation `y = p • (B *ᵥ y) + c`, with
`0 ≤ B ≤ M` entrywise, `p ≥ 0` and spectral radius of `p • M` below one, agree. -/
private lemma fixedPoint_unique (M B : Matrix ι ι ℝ) (hB0 : ∀ x y, 0 ≤ B x y)
    (hBM : ∀ x y, B x y ≤ M x y) (p : ℝ) (hp0 : 0 ≤ p)
    (hρ : matrixSpectralRadius (p • M) < 1) (c u w : ι → ℝ)
    (hu : u = p • (B *ᵥ u) + c) (hw : w = p • (B *ᵥ w) + c) : u = w := by
  have hM0 : ∀ x y, 0 ≤ (p • M) x y := fun x y => by
    simpa using mul_nonneg hp0 ((hB0 x y).trans (hBM x y))
  have hd : u - w = p • (B *ᵥ (u - w)) := by
    rw [Matrix.mulVec_sub, smul_sub]
    nth_rewrite 1 [hu]; nth_rewrite 1 [hw]
    abel
  have h0 := eq_zero_of_abs_le_mulVec (p • M) hM0 hρ (u - w) fun x => by
    have hx : (u - w) x = p * ∑ y, B x y * (u - w) y := by
      have := congrFun hd x
      simpa [Matrix.mulVec, dotProduct] using this
    have hrhs : ((p • M) *ᵥ fun y => |(u - w) y|) x = p * ∑ y, M x y * |(u - w) y| := by
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [hrhs, hx, abs_mul, abs_of_nonneg hp0]
    refine mul_le_mul_of_nonneg_left ?_ hp0
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [abs_mul, abs_of_nonneg (hB0 x y)]
    exact mul_le_mul_of_nonneg_right (hBM x y) (abs_nonneg _)
  exact sub_eq_zero.mp h0

end Uniqueness

section Supports

variable {n L : ℕ}

open Classical in
/-- On vectors supported on layer `i`, the column-block truncation `A⁽ⁱ⁾` of a block-diagonal
matrix acts as `A`, and its image is again supported on layer `i`. -/
private lemma colBlockZero_mulVec_of_support (A : Matrix (Fin n × Fin L) (Fin n × Fin L) ℝ)
    (i : Fin L) (v : Fin n × Fin L → ℝ) (hv : ∀ x, x.2 ≠ i → v x = 0) :
    colBlockZero n L A i *ᵥ v = A *ᵥ v := by
  funext x
  simp only [Matrix.mulVec, dotProduct, colBlockZero]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y.2 = i
  · simp [hy]
  · simp [hy, hv y hy]

open Classical in
/-- A solution of a fixed-point equation for `A⁽ⁱ⁾` whose constant is supported on layer `i`
is supported on layer `i` when `A` is block diagonal. -/
private lemma support_of_colBlockZero (A : Matrix (Fin n × Fin L) (Fin n × Fin L) ℝ)
    (hA_block : ∀ x y, x.2 ≠ y.2 → A x y = 0) (i : Fin L) (p : ℝ)
    (c v : Fin n × Fin L → ℝ) (hc : ∀ x, x.2 ≠ i → c x = 0)
    (hv : v = p • ((colBlockZero n L A i) *ᵥ v) + c) : ∀ x, x.2 ≠ i → v x = 0 := by
  intro x hx
  have hrow : (colBlockZero n L A i *ᵥ v) x = 0 := by
    simp only [Matrix.mulVec, dotProduct, colBlockZero]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy : y.2 = i
    · simp [hy, hA_block x y (by rw [hy]; exact hx)]
    · simp [hy]
  rw [hv]
  simp [hrow, hc x hx]

open Classical in
private lemma layerIndicator_support (i : Fin L) :
    ∀ x : Fin n × Fin L, x.2 ≠ i → layerIndicator n L i x = 0 := by
  intro x hx
  simp [layerIndicator, hx]

open Classical in
private lemma sum_layerIndicator : ∑ i : Fin L, layerIndicator n L i = allOnesVec n L := by
  funext x
  simp [layerIndicator, allOnesVec, Finset.sum_apply]

open Classical in
private lemma sum_queryIndicator (i : Fin L) {K : ℕ} (Q : Fin K → Finset (Fin n))
    (hQ : ∀ a : Fin n, ∃! k : Fin K, a ∈ Q k) :
    ∑ k, queryIndicator n L i (Q k) = layerIndicator n L i := by
  funext x
  simp only [Finset.sum_apply, queryIndicator, layerIndicator]
  by_cases hx : x.2 = i
  · obtain ⟨k₀, hk₀, huniq⟩ := hQ x.1
    simp only [hx, true_and, ite_true]
    rw [Finset.sum_eq_single k₀ (fun k _ hk => by
      simp [show x.1 ∉ Q k from fun h => hk (huniq k h)]) (by simp)]
    simp [hk₀]
  · simp [hx]

end Supports

/-- **Additive decomposition of the MultiCens multilayer centralities
(decomposability).** On a multilayer network with `L` layers over `n` genes
(`N = n * L` gene-tissue nodes, indexed here by `Fin n × Fin L`), let the
supra-adjacency matrix split as `M = A + C` with `A` block-diagonal
(within-layer edges) and `C` having zero diagonal blocks (between-layer edges),
entrywise nonnegative, with `ρ(p * M) < 1` for damping `0 ≤ p < 1`. Let `x`,
`l`, `g`, `lᵢ`, `gᵢ` and the local-set and query-set vectors be the versatility,
local, global, layer-specific and query-set centralities defined by their
PageRank-type fixed-point equations (the same equations as in
`multicens_convergence`). Then versatility splits into local and global
centrality (`l + g = (L + 1) * x`); the layer-specific centralities sum to the
global ones (`∑ i, lᵢ = l` and `∑ i, gᵢ = g`); and if the sets `Q₁, …, Q_K`
partition the nodes of layer `i`, the local-set vectors sum to `lᵢ` and the
query-set vectors sum to `gᵢ`.

The hypotheses `0 < n` and `0 < L` (nonempty gene set and tissue set) and the
block structure and nonnegativity of `A` and `C` are the page's setup, made
explicit as in `multicens_convergence`. The partition hypothesis is stated as
each gene lying in a unique `Q k`.

Source: T. Kumar, R. Sethuraman, S. Mitra, B. Ravindran, M. Narayanan,
"MultiCens: Multilayer network centrality measures to uncover molecular
mediators of tissue-tissue communication", PLoS Computational Biology (2023),
Methods Eqs. 1-10, Lemmas 5-8 and Theorem 2 (decomposability, Eqs. 11-14),
https://doi.org/10.1371/journal.pcbi.1011022. -/
theorem multicens_decomposability
    (n L : ℕ) (hn : 0 < n) (hL : 0 < L)
    (A C : Matrix (Fin n × Fin L) (Fin n × Fin L) ℝ)
    (hA_nonneg : ∀ x y, 0 ≤ A x y)
    (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hA_block : ∀ x y, x.2 ≠ y.2 → A x y = 0)
    (hC_block : ∀ x y, x.2 = y.2 → C x y = 0)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hρ : matrixSpectralRadius (p • (A + C)) < 1) :
    (∀ (x l g : Fin n × Fin L → ℝ),
      (x = p • ((A + C) *ᵥ x) +
        ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L) →
      (l = p • (A *ᵥ l) + ((1 - p) / (n : ℝ)) • allOnesVec n L) →
      (g = p • (((A + C) *ᵥ g) + (C *ᵥ l)) +
        ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L) →
      l + g = ((L + 1 : ℕ) : ℝ) • x) ∧
    (∀ (l : Fin n × Fin L → ℝ) (li : Fin L → Fin n × Fin L → ℝ),
      (l = p • (A *ᵥ l) + ((1 - p) / (n : ℝ)) • allOnesVec n L) →
      (∀ i, li i = p • ((colBlockZero n L A i) *ᵥ (li i)) +
        ((1 - p) / (n : ℝ)) • layerIndicator n L i) →
      ∑ i, li i = l) ∧
    (∀ (l g : Fin n × Fin L → ℝ)
      (li gi : Fin L → Fin n × Fin L → ℝ),
      (l = p • (A *ᵥ l) + ((1 - p) / (n : ℝ)) • allOnesVec n L) →
      (g = p • (((A + C) *ᵥ g) + (C *ᵥ l)) +
        ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L) →
      (∀ i, li i = p • ((colBlockZero n L A i) *ᵥ (li i)) +
        ((1 - p) / (n : ℝ)) • layerIndicator n L i) →
      (∀ i, gi i = p • (((A + C) *ᵥ (gi i)) + (C *ᵥ (li i))) +
        ((1 - p) / ((n * L : ℕ) : ℝ)) • layerIndicator n L i) →
      ∑ i, gi i = g) ∧
    (∀ (i : Fin L) (li0 : Fin n × Fin L → ℝ) (K : ℕ)
      (Q : Fin K → Finset (Fin n)) (s : Fin K → Fin n × Fin L → ℝ),
      (li0 = p • ((colBlockZero n L A i) *ᵥ li0) +
        ((1 - p) / (n : ℝ)) • layerIndicator n L i) →
      (∀ a : Fin n, ∃! k : Fin K, a ∈ Q k) →
      (∀ k, s k = p • ((colBlockZero n L A i) *ᵥ (s k)) +
        ((1 - p) / (n : ℝ)) • queryIndicator n L i (Q k)) →
      ∑ k, s k = li0) ∧
    (∀ (i : Fin L) (li0 gi0 : Fin n × Fin L → ℝ) (K : ℕ)
      (Q : Fin K → Finset (Fin n))
      (s q : Fin K → Fin n × Fin L → ℝ),
      (li0 = p • ((colBlockZero n L A i) *ᵥ li0) +
        ((1 - p) / (n : ℝ)) • layerIndicator n L i) →
      (gi0 = p • (((A + C) *ᵥ gi0) + (C *ᵥ li0)) +
        ((1 - p) / ((n * L : ℕ) : ℝ)) • layerIndicator n L i) →
      (∀ a : Fin n, ∃! k : Fin K, a ∈ Q k) →
      (∀ k, s k = p • ((colBlockZero n L A i) *ᵥ (s k)) +
        ((1 - p) / (n : ℝ)) • queryIndicator n L i (Q k)) →
      (∀ k, q k = p • (((A + C) *ᵥ (q k)) + (C *ᵥ (s k))) +
        ((1 - p) / ((n * L : ℕ) : ℝ)) • queryIndicator n L i (Q k)) →
      ∑ k, q k = gi0) := by
  -- The proof does not need the zero diagonal blocks of `C`, only its nonnegativity.
  have _hC_block := hC_block
  -- entrywise bounds for the three matrices that occur
  have hAC0 : ∀ x y, 0 ≤ (A + C) x y := fun x y => add_nonneg (hA_nonneg x y) (hC_nonneg x y)
  have hAle : ∀ x y, A x y ≤ (A + C) x y := fun x y => by
    simpa using hC_nonneg x y
  have hBi0 : ∀ i x y, 0 ≤ colBlockZero n L A i x y := fun i x y => by
    unfold colBlockZero; split_ifs <;> simp [hA_nonneg]
  have hBile : ∀ i x y, colBlockZero n L A i x y ≤ (A + C) x y := fun i x y => by
    unfold colBlockZero; split_ifs
    · exact hAle x y
    · exact hAC0 x y
  have uniq := fun (B : Matrix (Fin n × Fin L) (Fin n × Fin L) ℝ) hB0 hBM =>
    fixedPoint_unique (A + C) B hB0 hBM p hp0 hρ
  -- the sum of the layer-specific local centralities is the local centrality
  have part2 : ∀ (l : Fin n × Fin L → ℝ) (li : Fin L → Fin n × Fin L → ℝ),
      (l = p • (A *ᵥ l) + ((1 - p) / (n : ℝ)) • allOnesVec n L) →
      (∀ i, li i = p • ((colBlockZero n L A i) *ᵥ (li i)) +
        ((1 - p) / (n : ℝ)) • layerIndicator n L i) →
      ∑ i, li i = l := by
    intro l li hl hli
    have hcol : ∀ i, colBlockZero n L A i *ᵥ li i = A *ᵥ li i := fun i =>
      colBlockZero_mulVec_of_support A i (li i)
        (support_of_colBlockZero A hA_block i p _ (li i)
          (fun x hx => by simp [layerIndicator_support i x hx]) (hli i))
    refine uniq A hA_nonneg hAle _ _ _ ?_ hl
    calc ∑ i, li i
        = ∑ i, (p • (A *ᵥ li i) + ((1 - p) / (n : ℝ)) • layerIndicator n L i) :=
          Finset.sum_congr rfl fun i _ => by rw [← hcol i]; exact hli i
      _ = p • (A *ᵥ ∑ i, li i) + ((1 - p) / (n : ℝ)) • allOnesVec n L := by
          rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
            Matrix.mulVec_sum, sum_layerIndicator]
  -- the sum of the local-set centralities over a partition is the layer-specific one
  have part4 : ∀ (i : Fin L) (li0 : Fin n × Fin L → ℝ) (K : ℕ)
      (Q : Fin K → Finset (Fin n)) (s : Fin K → Fin n × Fin L → ℝ),
      (li0 = p • ((colBlockZero n L A i) *ᵥ li0) +
        ((1 - p) / (n : ℝ)) • layerIndicator n L i) →
      (∀ a : Fin n, ∃! k : Fin K, a ∈ Q k) →
      (∀ k, s k = p • ((colBlockZero n L A i) *ᵥ (s k)) +
        ((1 - p) / (n : ℝ)) • queryIndicator n L i (Q k)) →
      ∑ k, s k = li0 := by
    intro i li0 K Q s hli0 hQ hs
    refine uniq _ (hBi0 i) (hBile i) _ _ _ ?_ hli0
    calc ∑ k, s k
        = ∑ k, (p • ((colBlockZero n L A i) *ᵥ s k) +
            ((1 - p) / (n : ℝ)) • queryIndicator n L i (Q k)) :=
          Finset.sum_congr rfl fun k _ => hs k
      _ = p • ((colBlockZero n L A i) *ᵥ ∑ k, s k) +
            ((1 - p) / (n : ℝ)) • layerIndicator n L i := by
          rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
            Matrix.mulVec_sum, sum_queryIndicator i Q hQ]
  refine ⟨?_, part2, ?_, part4, ?_⟩
  · -- versatility splits into local and global centrality
    intro x l g hx hl hg
    have hnL : ((n * L : ℕ) : ℝ) ≠ 0 := by positivity
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have hconst : (1 - p) / (n : ℝ) + (1 - p) / ((n * L : ℕ) : ℝ) =
        ((L + 1 : ℕ) : ℝ) * ((1 - p) / ((n * L : ℕ) : ℝ)) := by
      push_cast at hnL ⊢
      field_simp
    refine uniq (A + C) hAC0 (fun _ _ => le_rfl)
      ((((L + 1 : ℕ) : ℝ) * ((1 - p) / ((n * L : ℕ) : ℝ))) • allOnesVec n L) _ _ ?_ ?_
    · calc l + g
          = (p • (A *ᵥ l) + ((1 - p) / (n : ℝ)) • allOnesVec n L) +
              (p • (((A + C) *ᵥ g) + (C *ᵥ l)) +
                ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L) := by
            nth_rewrite 1 [hl]; nth_rewrite 1 [hg]; rfl
        _ = p • ((A + C) *ᵥ (l + g)) +
              (((L + 1 : ℕ) : ℝ) * ((1 - p) / ((n * L : ℕ) : ℝ))) • allOnesVec n L := by
            rw [← hconst]
            simp only [Matrix.add_mulVec, Matrix.mulVec_add]
            module
    · nth_rewrite 1 [hx]
      rw [Matrix.mulVec_smul]
      module
  · -- the layer-specific global centralities sum to the global centrality
    intro l g li gi hl hg hli hgi
    have hsum := part2 l li hl hli
    refine uniq (A + C) hAC0 (fun _ _ => le_rfl)
      (p • (C *ᵥ l) + ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L) _ _ ?_ ?_
    · calc ∑ i, gi i
          = ∑ i, (p • (((A + C) *ᵥ (gi i)) + (C *ᵥ (li i))) +
              ((1 - p) / ((n * L : ℕ) : ℝ)) • layerIndicator n L i) :=
            Finset.sum_congr rfl fun i _ => hgi i
        _ = p • ((A + C) *ᵥ ∑ i, gi i) +
              (p • (C *ᵥ l) + ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L) := by
            simp only [Finset.sum_add_distrib, ← Finset.smul_sum, ← Matrix.mulVec_sum,
              sum_layerIndicator, hsum, smul_add]
            abel
    · nth_rewrite 1 [hg]
      rw [smul_add, add_assoc]
  · -- the query-set centralities over a partition sum to the layer-specific global one
    intro i li0 gi0 K Q s q hli0 hgi0 hQ hs hq
    have hsum := part4 i li0 K Q s hli0 hQ hs
    refine uniq (A + C) hAC0 (fun _ _ => le_rfl)
      (p • (C *ᵥ li0) + ((1 - p) / ((n * L : ℕ) : ℝ)) • layerIndicator n L i) _ _ ?_ ?_
    · calc ∑ k, q k
          = ∑ k, (p • (((A + C) *ᵥ (q k)) + (C *ᵥ (s k))) +
              ((1 - p) / ((n * L : ℕ) : ℝ)) • queryIndicator n L i (Q k)) :=
            Finset.sum_congr rfl fun k _ => hq k
        _ = p • ((A + C) *ᵥ ∑ k, q k) +
              (p • (C *ᵥ li0) + ((1 - p) / ((n * L : ℕ) : ℝ)) • layerIndicator n L i) := by
            simp only [Finset.sum_add_distrib, ← Finset.smul_sum, ← Matrix.mulVec_sum,
              sum_queryIndicator i Q hQ, hsum, smul_add]
            abel
    · nth_rewrite 1 [hgi0]
      rw [smul_add, add_assoc]

end WantedExt.Biology.MultilayerDecomposabilityWanted
