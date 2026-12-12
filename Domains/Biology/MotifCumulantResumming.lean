/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Motif-cumulant resumming formula for mean network coherence

The exposed definitions specify mean matrix entries, motif moments, and the cumulant recursion.
The theorem proves summability of the motif-moment series and identifies its sum with both
the covariance resolvent and the cumulant resummation. Its hypotheses specify a finite nonempty
binary network, a positive baseline spectrum, the effective coupling, complex spectral stability,
summability of the weighted chain and branch cumulants, and a chain sum of absolute value
below one. The proof uses the Neumann series, first-block decompositions of compositions,
and summable convolutions.

Source: Y. Hu, J. Trousdale, K. Josić and E. Shea-Brown, "Local paths to global coherence:
cutting networks down to size", arXiv:1212.4239, Section II, Equations (1)–(4);
Section III, Equations (5)–(8) and Theorem III.1; Theorem V.1 for the explicit convergence
conditions; Appendix D for the cumulant recursions.
https://doi.org/10.48550/arXiv.1212.4239.
-/

@[expose] public section

namespace WantedExt.Biology.MotifCumulantResummingWanted

open scoped BigOperators Matrix

/-- The average of all entries, including diagonal entries: `⟨M⟩ = (∑ i, ∑ j, M i j) / N²`.

Source: Y. Hu, J. Trousdale, K. Josić and E. Shea-Brown, "Local paths to global coherence:
cutting networks down to size", arXiv:1212.4239, Section III, the mean `⟨·⟩` of Equation (5). -/
noncomputable def meanEntries {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (∑ i, ∑ j, M i j) / (N : ℝ) ^ 2

/-- The motif moment `μ(n, m) = N^(-(n+m+1)) ∑ i, ∑ j, (W₀ⁿ (W₀ᵀ)ᵐ) i j`. For a `0/1`
adjacency matrix with `W₀ i j = 1` for a connection from `j` to `i` (the source's convention), it
is the frequency of `(n, m)` motifs: pairs of directed walks of lengths `n` and `m` from a common
source. For any other real matrix it is the same weighted count. It gives `μ(0, 0) = 1` for a
nonempty network.

Source: Y. Hu, J. Trousdale, K. Josić and E. Shea-Brown, "Local paths to global coherence:
cutting networks down to size", arXiv:1212.4239, Section III, after Equation (5). -/
noncomputable def motifMoment {N : ℕ} (W₀ : Matrix (Fin N) (Fin N) ℝ)
    (n m : ℕ) : ℝ :=
  (∑ i, ∑ j, (W₀ ^ n * W₀ᵀ ^ m) i j) / (N : ℝ) ^ (n + m + 1)

/-- `κ` and `κ₂` are the chain and two-branch motif cumulants of `W₀`, where `μ` is
`motifMoment W₀`. For `n ≥ 1`, `μ(n, 0)` is the sum, over the compositions `(n₁, …, n_t)` of
`n`, of `κ(n₁) ⋯ κ(n_t)`. For `n, m ≥ 1`, `μ(n, m)` is the sum, over the compositions
`(n₁, …, n_t)` of `n` and `(m₁, …, m_s)` of `m`, of
`κ(n₂) ⋯ κ(n_t) · (κ₂(n₁, m₁) + κ(n₁) κ(m₁)) · κ(m₂) ⋯ κ(m_s)`.
Only positive lengths occur; a tail with no blocks has product one.

Source: Y. Hu, J. Trousdale, K. Josić and E. Shea-Brown, "Local paths to global coherence:
cutting networks down to size", arXiv:1212.4239, Section III, Equations (6)–(7). -/
def IsMotifCumulant {N : ℕ} (W₀ : Matrix (Fin N) (Fin N) ℝ)
    (κ : ℕ → ℝ) (κ₂ : ℕ → ℕ → ℝ) : Prop :=
  (∀ n : ℕ, motifMoment W₀ (n + 1) 0 =
    ∑ c : Composition (n + 1), (c.blocks.map κ).prod) ∧
  (∀ n m : ℕ, motifMoment W₀ (n + 1) (m + 1) =
    ∑ c : Composition (n + 1), ∑ d : Composition (m + 1),
      let i := c.blocksFun ⟨0, c.length_pos_of_pos (Nat.zero_lt_succ n)⟩
      let j := d.blocksFun ⟨0, d.length_pos_of_pos (Nat.zero_lt_succ m)⟩
      (c.blocks.tail.map κ).prod * (κ₂ i j + κ i * κ j) * (d.blocks.tail.map κ).prod)

private theorem weighted_moment (N : ℕ) (hN : 0 < N)
    (W : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) (n m : ℕ) :
    ((N : ℝ) * t) ^ (n + m) * motifMoment W n m =
      (∑ i, ∑ j, (((t • W) ^ n) * ((t • W) ^ m)ᵀ) i j) / (N : ℝ) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  simp only [motifMoment, smul_pow, Matrix.transpose_smul,
    Matrix.transpose_pow, smul_mul_smul, Matrix.smul_apply, smul_eq_mul]
  simp_rw [← Finset.mul_sum]
  rw [← pow_add, mul_pow, pow_succ]
  field_simp [hN']

private theorem powers_product_hasSum (N : ℕ) (K : Matrix (Fin N) (Fin N) ℝ)
    (hK : spectralRadius ℂ (K.map Complex.ofReal) < 1) :
    HasSum (fun p : ℕ × ℕ => K ^ p.1 * (K ^ p.2)ᵀ)
      ((1 - K)⁻¹ * ((1 - K)⁻¹)ᵀ) := by
  have hs := Matrix.hasSum_pow_of_spectralRadius_lt_one hK
  have he : ∀ i j, HasSum (fun n : ℕ => (K ^ n) i j) ((1 - K)⁻¹ i j) :=
    fun i j => Pi.hasSum.mp (Pi.hasSum.mp hs i) j
  refine Pi.hasSum.2 fun i => Pi.hasSum.2 fun j => ?_
  change HasSum (fun p : ℕ × ℕ => ∑ k, (K ^ p.1) i k * (K ^ p.2) j k)
    (∑ k, (1 - K)⁻¹ i k * (1 - K)⁻¹ j k)
  exact hasSum_sum fun k _ => (he i k).mul (he j k)
    (summable_mul_of_summable_norm (he i k).summable.norm
      (he j k).summable.norm)

private theorem moment_hasSum (N : ℕ) (hN : 0 < N)
    (W : Matrix (Fin N) (Fin N) ℝ) (t : ℝ)
    (hK : spectralRadius ℂ ((t • W).map Complex.ofReal) < 1) :
    HasSum (fun p : ℕ × ℕ => ((N : ℝ) * t) ^ (p.1 + p.2) * motifMoment W p.1 p.2)
      ((∑ i : Fin N, ∑ j : Fin N,
        ((1 - t • W)⁻¹ * ((1 - t • W)⁻¹)ᵀ : Matrix (Fin N) (Fin N) ℝ) i j) /
          (N : ℝ)) := by
  have hs := powers_product_hasSum N (t • W) hK
  have he := (hasSum_sum (s := Finset.univ) fun i _ =>
    hasSum_sum (s := Finset.univ) fun j _ => Pi.hasSum.mp (Pi.hasSum.mp hs i) j).div_const
    (N : ℝ)
  exact he.congr_fun fun p => weighted_moment N hN W t p.1 p.2

private theorem moment_expansion (N : ℕ) (hN : 0 < N)
    (W S : Matrix (Fin N) (Fin N) ℝ) (t b g : ℝ) (hb : 0 < b)
    (hg : g = (N : ℝ) * t)
    (hK : spectralRadius ℂ ((t • W).map Complex.ofReal) < 1)
    (hS : S = (1 - t • W)⁻¹ * (b • 1) * (1 - t • Wᵀ)⁻¹) :
    Summable (fun p : ℕ × ℕ => g ^ (p.1 + p.2) * motifMoment W p.1 p.2) ∧
    meanEntries S / b = (1 / (N : ℝ)) *
      (∑' p : ℕ × ℕ, g ^ (p.1 + p.2) * motifMoment W p.1 p.2) := by
  subst g
  have hs := moment_hasSum N hN W t hK
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq]
  have ht : (1 - t • Wᵀ)⁻¹ = ((1 - t • W)⁻¹)ᵀ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_smul]
  rw [hS, ht, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  simp only [meanEntries, Matrix.smul_apply, smul_eq_mul]
  simp_rw [← Finset.mul_sum]
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  field_simp [hn, hb.ne']

private def firstBlock (n : ℕ) (p : Σ i : Fin (n + 1), Composition (n - i.val)) :
    Composition (n + 1) where
  blocks := (p.1.val + 1) :: p.2.blocks
  blocks_pos := by
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · omega
    · exact p.2.blocks_pos hk
  blocks_sum := by
    simp only [List.sum_cons, p.2.blocks_sum]
    have := p.1.isLt
    omega

private theorem firstBlock_bijective (n : ℕ) : Function.Bijective (firstBlock n) := by
  constructor
  · rintro ⟨i, c⟩ ⟨j, d⟩ h
    have hblocks := congrArg Composition.blocks h
    change (i.val + 1) :: c.blocks = (j.val + 1) :: d.blocks at hblocks
    obtain ⟨hij, hcd⟩ := List.cons.inj hblocks
    have : i = j := Fin.ext (by omega)
    subst j
    rw [Composition.ext hcd]
  · rintro ⟨l, hpos, hsum⟩
    cases l with
    | nil => simp at hsum
    | cons b l =>
      cases b with
      | zero => simp at hpos
      | succ i =>
        simp only [List.sum_cons] at hsum
        let c : Composition (n - i) :=
          ⟨l, fun h => hpos (List.mem_cons_of_mem _ h), by omega⟩
        exact ⟨⟨⟨i, by omega⟩, c⟩, rfl⟩

private theorem composition_split_sum (n : ℕ) (F : ℕ → List ℕ → ℝ) :
    (∑ c : Composition (n + 1),
      F (c.blocksFun ⟨0, c.length_pos_of_pos (Nat.zero_lt_succ n)⟩) c.blocks.tail) =
    ∑ i : Fin (n + 1), ∑ c : Composition (n - i.val), F (i.val + 1) c.blocks := by
  let e := Equiv.ofBijective (firstBlock n) (firstBlock_bijective n)
  rw [← e.sum_comp, Fintype.sum_sigma]
  rfl

private theorem moment_zero (N : ℕ) (hN : 0 < N)
    (W : Matrix (Fin N) (Fin N) ℝ) : motifMoment W 0 0 = 1 := by
  simp [motifMoment, Matrix.one_apply, Nat.ne_of_gt hN]

private theorem chain_composition_sum (N : ℕ) (hN : 0 < N)
    (W : Matrix (Fin N) (Fin N) ℝ) (κ : ℕ → ℝ) (κ₂ : ℕ → ℕ → ℝ)
    (hc : IsMotifCumulant W κ κ₂) (k : ℕ) :
    motifMoment W k 0 = ∑ c : Composition k, (c.blocks.map κ).prod := by
  cases k with
  | zero =>
    rw [moment_zero N hN W]
    simp [(Composition.blocks_eq_nil _).mpr rfl, composition_card]
  | succ k => exact hc.1 k

private theorem chain_recurrence (N : ℕ) (hN : 0 < N)
    (W : Matrix (Fin N) (Fin N) ℝ) (κ : ℕ → ℝ) (κ₂ : ℕ → ℕ → ℝ)
    (hc : IsMotifCumulant W κ κ₂) (n : ℕ) :
    motifMoment W (n + 1) 0 =
      ∑ i ∈ Finset.range (n + 1), κ (i + 1) * motifMoment W (n - i) 0 := by
  have hall := chain_composition_sum N hN W κ κ₂ hc
  rw [hc.1 n]
  have he (c : Composition (n + 1)) : (c.blocks.map κ).prod =
      κ (c.blocksFun ⟨0, c.length_pos_of_pos (Nat.zero_lt_succ n)⟩) *
        (c.blocks.tail.map κ).prod := by
    rcases c with ⟨l, hp, hs⟩
    cases l with
    | nil => simp at hs
    | cons b l => rfl
  simp_rw [he]
  rw [composition_split_sum n (fun i l => κ i * (l.map κ).prod)]
  simp_rw [← Finset.mul_sum, ← hall]
  rw [Finset.sum_range]

private theorem chain_sum_inverse (N : ℕ) (hN : 0 < N)
    (W : Matrix (Fin N) (Fin N) ℝ) (g : ℝ)
    (κ : ℕ → ℝ) (κ₂ : ℕ → ℕ → ℝ) (hc : IsMotifCumulant W κ κ₂)
    (hm : Summable (fun n : ℕ => g ^ n * motifMoment W n 0))
    (hchain : Summable (fun n : ℕ => g ^ (n + 1) * κ (n + 1)))
    (hsmall : |∑' n : ℕ, g ^ (n + 1) * κ (n + 1)| < 1) :
    (∑' n : ℕ, g ^ n * motifMoment W n 0) =
      (1 - ∑' n : ℕ, g ^ (n + 1) * κ (n + 1))⁻¹ := by
  have hr (n : ℕ) : g ^ (n + 1) * motifMoment W (n + 1) 0 =
      ∑ i ∈ Finset.range (n + 1),
        (g ^ (i + 1) * κ (i + 1)) * (g ^ (n - i) * motifMoment W (n - i) 0) := by
    rw [chain_recurrence N hN W κ κ₂ hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have he : n + 1 = i + 1 + (n - i) := by
      have := Finset.mem_range.mp hi
      omega
    rw [he, pow_add]
    ring
  have he := hchain.tsum_mul_tsum_eq_tsum_sum_range hm
    (summable_mul_of_summable_norm hchain.norm hm.norm)
  have hsum := hm.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, pow_zero, one_mul, moment_zero N hN W] at hsum
  rw [tsum_congr hr, ← he] at hsum
  have hne : (1 - ∑' n : ℕ, g ^ (n + 1) * κ (n + 1)) ≠ 0 := by
    have := (abs_lt.mp hsmall).2
    linarith
  rw [← one_div]
  apply (eq_div_iff hne).2
  rw [mul_sub, mul_one]
  linarith

private theorem branch_recurrence (N : ℕ) (hN : 0 < N)
    (W : Matrix (Fin N) (Fin N) ℝ) (κ : ℕ → ℝ) (κ₂ : ℕ → ℕ → ℝ)
    (hc : IsMotifCumulant W κ κ₂) (n m : ℕ) :
    motifMoment W (n + 1) (m + 1) =
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        motifMoment W (n - i.val) 0 * (κ₂ (i.val + 1) (j.val + 1) +
          κ (i.val + 1) * κ (j.val + 1)) * motifMoment W (m - j.val) 0 := by
  rw [hc.2 n m]
  change (∑ c : Composition (n + 1),
    (fun i l => ∑ d : Composition (m + 1), (l.map κ).prod *
      (κ₂ i (d.blocksFun ⟨0, d.length_pos_of_pos (Nat.zero_lt_succ m)⟩) +
        κ i * κ (d.blocksFun ⟨0, d.length_pos_of_pos (Nat.zero_lt_succ m)⟩)) *
          (d.blocks.tail.map κ).prod)
      (c.blocksFun ⟨0, c.length_pos_of_pos (Nat.zero_lt_succ n)⟩) c.blocks.tail) = _
  rw [composition_split_sum n (fun i l => ∑ d : Composition (m + 1),
    (l.map κ).prod *
      (κ₂ i (d.blocksFun ⟨0, d.length_pos_of_pos (Nat.zero_lt_succ m)⟩) +
        κ i * κ (d.blocksFun ⟨0, d.length_pos_of_pos (Nat.zero_lt_succ m)⟩)) *
          (d.blocks.tail.map κ).prod)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh (c : Composition (n - i.val)) :
      (∑ d : Composition (m + 1), (c.blocks.map κ).prod *
        (κ₂ (i.val + 1) (d.blocksFun ⟨0, d.length_pos_of_pos (Nat.zero_lt_succ m)⟩) +
          κ (i.val + 1) * κ (d.blocksFun ⟨0, d.length_pos_of_pos (Nat.zero_lt_succ m)⟩)) *
            (d.blocks.tail.map κ).prod) =
      ∑ j : Fin (m + 1), ∑ d : Composition (m - j.val), (c.blocks.map κ).prod *
        (κ₂ (i.val + 1) (j.val + 1) + κ (i.val + 1) * κ (j.val + 1)) *
          (d.blocks.map κ).prod :=
    composition_split_sum m (fun j l => (c.blocks.map κ).prod *
      (κ₂ (i.val + 1) j + κ (i.val + 1) * κ j) * (l.map κ).prod)
  simp_rw [hh]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.sum_mul,
    ← chain_composition_sum N hN W κ κ₂ hc,
    ← chain_composition_sum N hN W κ κ₂ hc]

private def convolutionFiberEquiv (n m : ℕ) :
    (Fin (n + 1) × Fin (m + 1)) ≃
      ↑((fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
        (q.1.1 + q.2.1, q.1.2 + q.2.2)) ⁻¹' {(n, m)}) where
  toFun p := ⟨((p.1.val, p.2.val), (n - p.1.val, m - p.2.val)), by
    have := p.1.isLt
    have := p.2.isLt
    ext <;> simp only <;> omega⟩
  invFun q := (⟨q.1.1.1, by have := congrArg Prod.fst q.2; simp only at this; omega⟩,
    ⟨q.1.1.2, by have := congrArg Prod.snd q.2; simp only at this; omega⟩)
  left_inv p := by rfl
  right_inv q := by
    apply Subtype.ext
    have h₁ := congrArg Prod.fst q.2
    have h₂ := congrArg Prod.snd q.2
    simp only at h₁ h₂
    ext <;> dsimp <;> omega

private theorem double_convolution_hasSum (u : ℕ → ℝ) (H : ℕ × ℕ → ℝ)
    (U V : ℝ) (hu : HasSum u U) (hH : HasSum H V) :
    HasSum (fun p : ℕ × ℕ =>
      ∑ i ∈ Finset.range (p.1 + 1), ∑ j ∈ Finset.range (p.2 + 1),
        u (p.1 - i) * H (i, j) * u (p.2 - j)) (V * U ^ 2) := by
  have hv := hu.mul hu (summable_mul_of_summable_norm hu.summable.norm hu.summable.norm)
  have hh := hH.mul hv (summable_mul_of_summable_norm hH.summable.norm hv.summable.norm)
  have hf := hh.tsum_fiberwise
    (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1 + q.2.1, q.1.2 + q.2.2))
  rw [← pow_two] at hf
  refine hf.congr_fun fun p => ?_
  rcases p with ⟨n, m⟩
  rw [← (convolutionFiberEquiv n m).tsum_eq, tsum_fintype, Fintype.sum_prod_type]
  simp only [convolutionFiberEquiv, Equiv.coe_fn_mk]
  rw [Finset.sum_range]
  simp_rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem moment_axis_symm (N n : ℕ) (W : Matrix (Fin N) (Fin N) ℝ) :
    motifMoment W 0 n = motifMoment W n 0 := by
  simp only [motifMoment, pow_zero, Matrix.one_mul, Matrix.mul_one, zero_add, add_zero,
    ← Matrix.transpose_pow]
  simp only [Matrix.transpose_apply]
  rw [Finset.sum_comm]

private theorem moment_resummation (N : ℕ) (hN : 0 < N)
    (W : Matrix (Fin N) (Fin N) ℝ) (g : ℝ) (κ : ℕ → ℝ) (κ₂ : ℕ → ℕ → ℝ)
    (hm : Summable (fun p : ℕ × ℕ => g ^ (p.1 + p.2) * motifMoment W p.1 p.2))
    (hc : IsMotifCumulant W κ κ₂)
    (hchain : Summable (fun n : ℕ => g ^ (n + 1) * κ (n + 1)))
    (hbranches : Summable (fun p : ℕ × ℕ =>
      g ^ (p.1 + 1 + (p.2 + 1)) * κ₂ (p.1 + 1) (p.2 + 1)))
    (hsmall : |∑' n : ℕ, g ^ (n + 1) * κ (n + 1)| < 1) :
    (∑' p : ℕ × ℕ, g ^ (p.1 + p.2) * motifMoment W p.1 p.2) =
      ((1 - ∑' n : ℕ, g ^ (n + 1) * κ (n + 1))⁻¹) ^ 2 *
        (1 + ∑' p : ℕ × ℕ, g ^ (p.1 + 1 + (p.2 + 1)) * κ₂ (p.1 + 1) (p.2 + 1)) := by
  let M (p : ℕ × ℕ) := g ^ (p.1 + p.2) * motifMoment W p.1 p.2
  let u (n : ℕ) := g ^ n * motifMoment W n 0
  let C := ∑' n : ℕ, g ^ (n + 1) * κ (n + 1)
  let B := ∑' p : ℕ × ℕ, g ^ (p.1 + 1 + (p.2 + 1)) * κ₂ (p.1 + 1) (p.2 + 1)
  let U := ∑' n : ℕ, u n
  let H (p : ℕ × ℕ) := g ^ (p.1 + 1 + (p.2 + 1)) *
    (κ₂ (p.1 + 1) (p.2 + 1) + κ (p.1 + 1) * κ (p.2 + 1))
  have hM : Summable M := hm
  have hu : Summable u := by
    have hi := hM.comp_injective (i := fun n : ℕ => (n, 0))
      (fun _ _ h => congrArg Prod.fst h)
    simpa [M, u, Function.comp_def] using hi
  have hcc := hchain.hasSum.mul hchain.hasSum
    (summable_mul_of_summable_norm hchain.norm hchain.norm)
  have hH : HasSum H (B + C ^ 2) := by
    have hh := hbranches.hasSum.add hcc
    rw [← pow_two] at hh
    refine hh.congr_fun fun p => ?_
    dsimp [H]
    rw [pow_add]
    ring
  have hconv := double_convolution_hasSum u H U (B + C ^ 2) hu.hasSum hH
  have hp (n m : ℕ) : M (n + 1, m + 1) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        u (n - i) * H (i, j) * u (m - j) := by
    dsimp [M, u, H]
    rw [branch_recurrence N hN W κ κ₂ hc]
    simp_rw [Finset.sum_range]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have he : n + 1 + (m + 1) =
        (n - i.val) + (i.val + 1 + (j.val + 1)) + (m - j.val) := by
      have := i.isLt
      have := j.isLt
      omega
    have hpow : g ^ (n + 1 + (m + 1)) =
        g ^ (n - i.val) * g ^ (i.val + 1 + (j.val + 1)) * g ^ (m - j.val) := by
      rw [he, pow_add, pow_add]
    rw [hpow]
    ring
  have hpp : HasSum (fun p : ℕ × ℕ => M (p.1 + 1, p.2 + 1))
      ((B + C ^ 2) * U ^ 2) := hconv.congr_fun fun p => hp p.1 p.2
  have hup : Summable (fun n : ℕ => u (n + 1)) :=
    hu.comp_injective (i := fun n : ℕ => n + 1) (fun _ _ h => Nat.add_right_cancel h)
  have hz : u 0 = 1 := by simp [u, moment_zero N hN W]
  have hl (n : ℕ) : M (0, n) = u n := by
    simp [M, u, moment_axis_symm]
  have hr (n : ℕ) : M (n, 0) = u n := by simp [M, u]
  have hpos : (∑' n : ℕ, u (n + 1)) = U - 1 := by
    have he := hu.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, hz] at he
    dsimp [U]
    linarith
  have hrow (n : ℕ) : (∑' m : ℕ, M (n + 1, m)) =
      u (n + 1) + ∑' m : ℕ, M (n + 1, m + 1) := by
    simpa only [hr] using (hM.prod_factor (n + 1)).tsum_eq_zero_add
  have htotal : (∑' p : ℕ × ℕ, M p) = (B + C ^ 2) * U ^ 2 + 2 * U - 1 := by
    rw [hM.tsum_prod, hM.prod.tsum_eq_zero_add,
      (hM.prod_factor 0).tsum_eq_zero_add]
    simp_rw [hl]
    rw [hz, hpos]
    simp_rw [hrow]
    rw [hup.tsum_add hpp.summable.prod, hpos, ← hpp.summable.tsum_prod, hpp.tsum_eq]
    ring
  have hU := chain_sum_inverse N hN W g κ κ₂ hc hu hchain hsmall
  change U = (1 - C)⁻¹ at hU
  have hne : 1 - C ≠ 0 := by
    have he := (abs_lt.mp hsmall).2
    change C < 1 at he
    linarith
  have hCU : C * U = U - 1 := by
    have he : U * (1 - C) = 1 := by rw [hU, inv_mul_cancel₀ hne]
    linarith
  have hsq := congrArg (fun x : ℝ => x ^ 2) hCU
  change (∑' p : ℕ × ℕ, M p) = ((1 - C)⁻¹) ^ 2 * (1 + B)
  rw [htotal, ← hU]
  nlinarith only [hsq]

/-- At zero frequency, the mean coherence of a finite nonempty homogeneous linear network
with binary adjacency `W₀`, uniform weight `w`, real response `a = Ã(0)`, and positive baseline
spectrum `Sₓ` equals both the motif-moment series and its motif-cumulant resummation.
The covariance resolvent represents independent identically distributed baselines with spectral
matrix `Sₓ I`; the effective coupling is `g = N a w`. Stability uses the complex spectrum of
the real coupling matrix: the spectral radius of `a w W₀` over `ℂ` is less than `1`. The motif
moments are `μ(n, m) = N^(-(n+m+1)) ∑ i, ∑ j, (W₀ⁿ (W₀ᵀ)ᵐ) i j`.

The source's analytic convergence conditions are explicit: the series of `gⁿ κ(n)` over `n ≥ 1`
and of `g^(n+m) κ₂(n, m)` over `n, m ≥ 1` converge absolutely, and the absolute value of the
chain sum (over `n ≥ 1`) is less than one. Network stability makes the moment series converge
absolutely.

Source: Y. Hu, J. Trousdale, K. Josić and E. Shea-Brown, "Local paths to global coherence:
cutting networks down to size", arXiv:1212.4239, Section II, Equations (1)–(4);
Section III, Equations (5)–(8) and Theorem III.1; Theorem V.1 for the explicit convergence
conditions; Appendix D for the cumulant recursions.
https://doi.org/10.48550/arXiv.1212.4239. -/
public theorem meanCoherence_eq_motifCumulantResummation
    (N : ℕ) (hN : 0 < N) (W₀ Sᵧ : Matrix (Fin N) (Fin N) ℝ)
    (a w Sₓ g : ℝ) (κ : ℕ → ℝ) (κ₂ : ℕ → ℕ → ℝ)
    (hbinary : ∀ i j, W₀ i j = 0 ∨ W₀ i j = 1)
    (hbaseline : 0 < Sₓ) (hg : g = (N : ℝ) * a * w)
    (hstable : spectralRadius ℂ (((a * w) • W₀).map Complex.ofReal) < 1)
    (hcovariance : Sᵧ = (1 - (a * w) • W₀)⁻¹ * (Sₓ • 1) *
      (1 - (a * w) • W₀ᵀ)⁻¹)
    (hcumulants : IsMotifCumulant W₀ κ κ₂)
    (hchain : Summable (fun n : ℕ => g ^ (n + 1) * κ (n + 1)))
    (hbranches : Summable (fun p : ℕ × ℕ =>
      g ^ (p.1 + 1 + (p.2 + 1)) * κ₂ (p.1 + 1) (p.2 + 1)))
    (hsmall : |∑' n : ℕ, g ^ (n + 1) * κ (n + 1)| < 1) :
    Summable (fun p : ℕ × ℕ => g ^ (p.1 + p.2) * motifMoment W₀ p.1 p.2) ∧
    meanEntries Sᵧ / Sₓ = (1 / (N : ℝ)) *
      (∑' p : ℕ × ℕ, g ^ (p.1 + p.2) * motifMoment W₀ p.1 p.2) ∧
    meanEntries Sᵧ / Sₓ = (1 / (N : ℝ)) *
      ((1 - ∑' n : ℕ, g ^ (n + 1) * κ (n + 1))⁻¹) ^ 2 *
      (1 + ∑' p : ℕ × ℕ, g ^ (p.1 + 1 + (p.2 + 1)) * κ₂ (p.1 + 1) (p.2 + 1)) := by
  have _ := hbinary
  obtain ⟨hm, he⟩ := moment_expansion N hN W₀ Sᵧ (a * w) Sₓ g hbaseline
    (by simpa only [mul_assoc] using hg) hstable hcovariance
  have hr := moment_resummation N hN W₀ g κ κ₂ hm hcumulants hchain hbranches hsmall
  exact ⟨hm, he, by rw [he, hr, mul_assoc]⟩

end WantedExt.Biology.MotifCumulantResummingWanted
