/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order.Basic
import MathlibExt.Analysis.SpectralRadiusSummableReal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Local and global PageRank centralities of multilayer networks

The MultiCens centrality measures on a multi-tissue gene network, viewed as a
multilayer network with `L` layers (tissues) over `n` genes: the all-ones vector
`allOnesVec`, the layer restriction `layerIndicator`, the column-block zeroing
`colBlockZero`, the query-set indicator `queryIndicator`, the complexified
spectral radius `matrixSpectralRadius`, and their convergence theorem
`multicens_convergence`: each fixed-point equation has a unique solution,
reached by its defining iteration from any starting vector.

Source: T. Kumar, R. Sethuraman, S. Mitra, B. Ravindran, M. Narayanan,
"MultiCens: Multilayer network centrality measures to uncover molecular
mediators of tissue-tissue communication", PLoS Computational Biology (2023),
Methods Eqs. 1-10, Lemmas 1-4 and Theorem 1 (convergence),
https://doi.org/10.1371/journal.pcbi.1011022.
-/

@[expose] public section

namespace WantedExt.Biology.MultilayerPageRankWanted

open scoped Topology Matrix ENNReal

/-- The all-ones vector on the `n * L` gene-tissue nodes. -/
def allOnesVec (n L : ℕ) : Fin n × Fin L → ℝ := fun _ => 1

open Classical in
/-- The restriction `1⁽ⁱ⁾` of the all-ones vector to layer `i`: one on the
nodes of layer `i`, zero elsewhere. -/
def layerIndicator (n L : ℕ) (i : Fin L) : Fin n × Fin L → ℝ :=
  fun x => if x.2 = i then 1 else 0

open Classical in
/-- The matrix `A⁽ⁱ⁾`: the matrix `A` with all column blocks except block `i`
set to zero. -/
def colBlockZero (n L : ℕ) (A : Matrix (Fin n × Fin L) (Fin n × Fin L) ℝ)
    (i : Fin L) : Matrix (Fin n × Fin L) (Fin n × Fin L) ℝ :=
  fun x y => if y.2 = i then A x y else 0

open Classical in
/-- The indicator `1_{Q}` of a set `Q` of query genes in layer `i`: one on
the nodes `(g, i)` with `g ∈ Q`, zero elsewhere. -/
def queryIndicator (n L : ℕ) (i : Fin L) (Q : Finset (Fin n)) :
    Fin n × Fin L → ℝ :=
  fun x => if x.2 = i ∧ x.1 ∈ Q then 1 else 0

/-- The spectral radius `ρ(M)` of a real matrix, via its complexification. -/
noncomputable def matrixSpectralRadius {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : ℝ≥0∞ :=
  spectralRadius ℂ (M.map (algebraMap ℝ ℂ))

section SpectralBound

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Complexification commutes with matrix powers. -/
private theorem map_pow_eq {S : Type*} [Fintype S] [DecidableEq S]
    (T : Matrix S S ℝ) (k : ℕ) :
    (T.map Complex.ofReal) ^ k = (T ^ k).map Complex.ofReal := by
  change (T.map ⇑Complex.ofRealHom) ^ k = (T ^ k).map ⇑Complex.ofRealHom
  simpa [RingHom.mapMatrix_apply] using
    (map_pow (Complex.ofRealHom.mapMatrix (m := S)) T k).symm

/-- Entrywise nonnegativity is preserved by matrix powers. -/
private theorem pow_entry_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    (B : Matrix S S ℝ) (hB : ∀ x y, 0 ≤ B x y) (k : ℕ) :
    ∀ x y, 0 ≤ (B ^ k) x y := by
  induction k with
  | zero =>
    intro x y
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    intro x y
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_nonneg
    intro z _
    exact mul_nonneg (ih x z) (hB z y)

/-- Entrywise order of nonnegative matrices is preserved by powers. -/
private theorem pow_entry_le {S : Type*} [Fintype S] [DecidableEq S]
    (B M : Matrix S S ℝ) (hB : ∀ x y, 0 ≤ B x y)
    (hM : ∀ x y, 0 ≤ M x y) (hle : ∀ x y, B x y ≤ M x y) (k : ℕ) :
    ∀ x y, (B ^ k) x y ≤ (M ^ k) x y := by
  induction k with
  | zero =>
    intro x y
    simp only [pow_zero]
    exact le_rfl
  | succ k ih =>
    intro x y
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_le_sum
    intro z _
    exact mul_le_mul (ih x z) (hle z y) (hB z y)
      (pow_entry_nonneg M hM k x z)

/-- The `nnNorm` of a nonnegative real, viewed in `ℂ`. -/
private theorem nnNorm_ofReal_mk (r : ℝ) (hr : 0 ≤ r) :
    ‖((r : ℂ))‖₊ = ⟨r, hr⟩ := by
  have hnorm : ‖((r : ℂ))‖ = |r| := RCLike.norm_ofReal r
  apply Subtype.ext
  change ‖((r : ℂ))‖ = r
  rw [hnorm, abs_of_nonneg hr]

/-- Entries of a complexified scaled matrix. -/
private theorem map_smul_entry {S : Type*}
    (r : ℝ) (A : Matrix S S ℝ) (i j : S) :
    ((r • A).map Complex.ofReal) i j = ((r * A i j : ℝ) : ℂ) := rfl

/-- Entries of a complexified matrix. -/
private theorem map_entry {S : Type*}
    (A : Matrix S S ℝ) (i j : S) :
    (A.map Complex.ofReal) i j = ((A i j : ℝ) : ℂ) := rfl

/-- Norm comparison for complexified powers of ordered nonnegative matrices:
factoring the damping out of each row leaves the dominated row sums. -/
private theorem nnNorm_map_pow_le {S : Type*} [Fintype S] [DecidableEq S]
    (B M : Matrix S S ℝ) (hB : ∀ x y, 0 ≤ B x y)
    (hM : ∀ x y, 0 ≤ M x y) (hle : ∀ x y, B x y ≤ M x y)
    (p : ℝ) (hp0 : 0 ≤ p) (k : ℕ) :
    ‖(((p ^ k) • (B ^ k)).map Complex.ofReal)‖₊ ≤
      ⟨p ^ k, pow_nonneg hp0 k⟩ * ‖((M ^ k).map Complex.ofReal)‖₊ := by
  simp only [Matrix.linfty_opNNNorm_def]
  apply Finset.sup_le
  intro i _
  have hentry : ∀ j, ‖((((p ^ k) • (B ^ k)).map Complex.ofReal)) i j‖₊
      = ⟨p ^ k, pow_nonneg hp0 k⟩ * ‖(((B ^ k).map Complex.ofReal)) i j‖₊ := by
    intro j
    have hb : 0 ≤ (B ^ k) i j := pow_entry_nonneg B hB k i j
    have hpk : 0 ≤ (p ^ k) * (B ^ k) i j :=
      mul_nonneg (pow_nonneg hp0 k) hb
    rw [map_smul_entry, map_entry, nnNorm_ofReal_mk _ hpk,
      nnNorm_ofReal_mk _ hb]
    rfl
  have hrow : (∑ j, ‖((((p ^ k) • (B ^ k)).map Complex.ofReal)) i j‖₊)
      = ⟨p ^ k, pow_nonneg hp0 k⟩
        * (∑ j, ‖(((B ^ k).map Complex.ofReal)) i j‖₊) :=
    calc (∑ j, ‖((((p ^ k) • (B ^ k)).map Complex.ofReal)) i j‖₊)
        = ∑ j, ⟨p ^ k, pow_nonneg hp0 k⟩
          * ‖(((B ^ k).map Complex.ofReal)) i j‖₊ :=
          Finset.sum_congr rfl (fun j _ => hentry j)
      _ = ⟨p ^ k, pow_nonneg hp0 k⟩
          * (∑ j, ‖(((B ^ k).map Complex.ofReal)) i j‖₊) :=
          (Finset.mul_sum _ _ _).symm
  rw [hrow]
  have hle_row : (∑ j, ‖(((B ^ k).map Complex.ofReal)) i j‖₊)
      ≤ (∑ j, ‖(((M ^ k).map Complex.ofReal)) i j‖₊) := by
    apply Finset.sum_le_sum
    intro j _
    have hb : 0 ≤ (B ^ k) i j := pow_entry_nonneg B hB k i j
    have hm : 0 ≤ (M ^ k) i j := pow_entry_nonneg M hM k i j
    rw [map_entry, map_entry, nnNorm_ofReal_mk _ hb, nnNorm_ofReal_mk _ hm]
    exact pow_entry_le B M hB hM hle k i j
  have hle_sup : (∑ j, ‖(((M ^ k).map Complex.ofReal)) i j‖₊)
      ≤ Finset.univ.sup
        (fun i => ∑ j, ‖(((M ^ k).map Complex.ofReal)) i j‖₊) :=
    Finset.le_sup
      (f := fun i => ∑ j, ‖(((M ^ k).map Complex.ofReal)) i j‖₊)
      (Finset.mem_univ i)
  exact mul_le_mul_of_nonneg_left (le_trans hle_row hle_sup) zero_le

open Classical in
/-- Spectral-radius bound for a damped dominated matrix, via Gelfand's formula:
if `0 ≤ B ≤ M` entrywise with `ρ(M) ≤ 1` and `0 ≤ p < 1`, then the complexified
spectral radius of `p • B` is below `1`. -/
private theorem spectralRadius_map_smul_lt_one {S : Type*} [Fintype S]
    (B M : Matrix S S ℝ) (hB : ∀ x y, 0 ≤ B x y)
    (hM : ∀ x y, 0 ≤ M x y) (hle : ∀ x y, B x y ≤ M x y)
    (hρM : spectralRadius ℂ (M.map Complex.ofReal) ≤ 1)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    spectralRadius ℂ ((p • B).map Complex.ofReal) < 1 := by
  have gT := spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius
    ((p • B).map Complex.ofReal)
  have gX := spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius
    (M.map Complex.ofReal)
  have hpowT : ∀ k : ℕ, ((p • B).map Complex.ofReal) ^ k
      = (((p ^ k) • (B ^ k)).map Complex.ofReal) := by
    intro k
    rw [map_pow_eq, smul_pow]
  have hpowX : ∀ k : ℕ, (M.map Complex.ofReal) ^ k
      = ((M ^ k).map Complex.ofReal) := fun k => map_pow_eq M k
  have hseq : ∀ k : ℕ, 1 ≤ k →
      ((↑‖((p • B).map Complex.ofReal) ^ k‖₊ : ℝ≥0∞) ^ (1 / (k : ℝ))) ≤
        ENNReal.ofReal p
          * ((↑‖(M.map Complex.ofReal) ^ k‖₊ : ℝ≥0∞) ^ (1 / (k : ℝ))) := by
    intro k hk
    rw [hpowT k, hpowX k]
    have hnorm := nnNorm_map_pow_le B M hB hM hle p hp0 k
    have hnormE : (↑‖(((p ^ k) • (B ^ k)).map Complex.ofReal)‖₊ : ℝ≥0∞)
        ≤ (ENNReal.ofReal p) ^ k
          * (↑‖((M ^ k).map Complex.ofReal)‖₊ : ℝ≥0∞) := by
      have hA : (ENNReal.ofReal p) ^ k = ENNReal.ofReal (p ^ k) :=
        (ENNReal.ofReal_pow hp0 k).symm
      have hRHS : (ENNReal.ofReal p) ^ k
            * (↑‖((M ^ k).map Complex.ofReal)‖₊ : ℝ≥0∞)
          = (↑(⟨p ^ k, pow_nonneg hp0 k⟩
            * ‖((M ^ k).map Complex.ofReal)‖₊) : ℝ≥0∞) :=
        calc (ENNReal.ofReal p) ^ k
              * (↑‖((M ^ k).map Complex.ofReal)‖₊ : ℝ≥0∞)
            = ENNReal.ofReal (p ^ k)
              * (↑‖((M ^ k).map Complex.ofReal)‖₊ : ℝ≥0∞) := by
              rw [hA]
          _ = (↑(⟨p ^ k, pow_nonneg hp0 k⟩
              * ‖((M ^ k).map Complex.ofReal)‖₊) : ℝ≥0∞) := by
              rw [ENNReal.ofReal_eq_coe_nnreal (pow_nonneg hp0 k)]
              exact (ENNReal.coe_mul _ _).symm
      calc (↑‖(((p ^ k) • (B ^ k)).map Complex.ofReal)‖₊ : ℝ≥0∞)
          ≤ (↑(⟨p ^ k, pow_nonneg hp0 k⟩
            * ‖((M ^ k).map Complex.ofReal)‖₊) : ℝ≥0∞) :=
            ENNReal.coe_le_coe.mpr hnorm
        _ = (ENNReal.ofReal p) ^ k
            * (↑‖((M ^ k).map Complex.ofReal)‖₊ : ℝ≥0∞) := hRHS.symm
    calc ((↑‖(((p ^ k) • (B ^ k)).map Complex.ofReal)‖₊ : ℝ≥0∞))
            ^ (1 / (k : ℝ))
        ≤ (((ENNReal.ofReal p) ^ k
            * (↑‖((M ^ k).map Complex.ofReal)‖₊ : ℝ≥0∞))) ^ (1 / (k : ℝ)) :=
          ENNReal.rpow_le_rpow hnormE (by positivity)
      _ = (((ENNReal.ofReal p) ^ k) ^ (1 / (k : ℝ)))
          * ((↑‖((M ^ k).map Complex.ofReal)‖₊ : ℝ≥0∞) ^ (1 / (k : ℝ))) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = ENNReal.ofReal p
          * ((↑‖((M ^ k).map Complex.ofReal)‖₊ : ℝ≥0∞) ^ (1 / (k : ℝ))) := by
          congr 1
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          have hkpos : 0 < k := lt_of_lt_of_le zero_lt_one hk
          have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hkpos
          rw [mul_one_div_cancel hk0, ENNReal.rpow_one]
  have hlim : Filter.Tendsto
      (fun k : ℕ => ENNReal.ofReal p
        * ((↑‖(M.map Complex.ofReal) ^ k‖₊ : ℝ≥0∞) ^ (1 / (k : ℝ))))
      Filter.atTop
        (𝓝 (ENNReal.ofReal p * spectralRadius ℂ (M.map Complex.ofReal))) :=
    ENNReal.Tendsto.const_mul gX (Or.inr ENNReal.ofReal_ne_top)
  have hev : (fun k : ℕ => ((↑‖((p • B).map Complex.ofReal) ^ k‖₊ : ℝ≥0∞)
        ^ (1 / (k : ℝ))))
      ≤ᶠ[Filter.atTop]
      (fun k : ℕ => ENNReal.ofReal p
        * ((↑‖(M.map Complex.ofReal) ^ k‖₊ : ℝ≥0∞) ^ (1 / (k : ℝ)))) :=
    Filter.eventually_atTop.mpr ⟨1, fun k hk => hseq k hk⟩
  have hle : spectralRadius ℂ ((p • B).map Complex.ofReal)
      ≤ ENNReal.ofReal p * spectralRadius ℂ (M.map Complex.ofReal) :=
    le_of_tendsto_of_tendsto gT hlim hev
  calc spectralRadius ℂ ((p • B).map Complex.ofReal)
      ≤ ENNReal.ofReal p * spectralRadius ℂ (M.map Complex.ofReal) := hle
    _ ≤ ENNReal.ofReal p * 1 := mul_le_mul_of_nonneg_left hρM zero_le
    _ = ENNReal.ofReal p := mul_one _
    _ < 1 := ENNReal.ofReal_lt_one.mpr hp1

open Classical in
/-- Finite sums commute with `tsum`. -/
private theorem sum_tsum_swap {S : Type*} (h : S → ℕ → ℝ)
    (hh : ∀ j, Summable (h j)) (s : Finset S) :
    ∑ j ∈ s, ∑' n, h j n = ∑' n, ∑ j ∈ s, h j n := by
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, tsum_zero]
  | @insert a s ha ih =>
    have hsum : Summable (fun n => ∑ j ∈ s, h j n) :=
      summable_sum (s := s) (f := h) (fun j _ => hh j)
    have hadd : HasSum (fun n => h a n + ∑ j ∈ s, h j n)
        ((∑' n, h a n) + (∑' n, ∑ j ∈ s, h j n)) :=
      (hh a).hasSum.add hsum.hasSum
    have htsum : ∑' n, (h a n + ∑ j ∈ s, h j n)
        = (∑' n, h a n) + (∑' n, ∑ j ∈ s, h j n) :=
      hadd.tsum_eq
    calc ∑ j ∈ insert a s, ∑' n, h j n
        = (∑' n, h a n) + ∑ j ∈ s, ∑' n, h j n :=
          Finset.sum_insert ha
      _ = (∑' n, h a n) + (∑' n, ∑ j ∈ s, h j n) := by rw [ih]
      _ = ∑' n, (h a n + ∑ j ∈ s, h j n) := htsum.symm
      _ = ∑' n, ∑ j ∈ insert a s, h j n := by
          have heq : (fun n => h a n + ∑ j ∈ s, h j n)
              = (fun n => ∑ j ∈ insert a s, h j n) := by
            funext n
            rw [Finset.sum_insert ha]
          rw [heq]

open Classical in
/-- Convergence of an affine iteration `y ↦ T *ᵥ y + c` when the complexified
spectral radius of `T` is below `1`: unique fixed point, reached by the
iteration from any starting vector. -/
private theorem affine_iter_convergence {S : Type*} [Fintype S]
    (T : Matrix S S ℝ) (hρ : spectralRadius ℂ (T.map Complex.ofReal) < 1)
    (c : S → ℝ) :
    ∃! s : S → ℝ, (s = T *ᵥ s + c) ∧
      (∀ y0 : S → ℝ, Filter.Tendsto
        (fun k : ℕ => (fun y => T *ᵥ y + c)^[k] y0)
        Filter.atTop (𝓝 s)) := by
  have hsumE : ∀ (E : S → ℝ) (i : S),
      Summable (fun n => ((T ^ n).mulVec E) i) :=
    fun E i => summable_pow_mulVec_apply_of_spectralRadius_map_lt_one T hρ E i
  set w : S → ℝ := fun i => ∑' n, ((T ^ n).mulVec c) i with hw_def
  have hw_eq : ∀ i, w i = ∑' n, ((T ^ n).mulVec c) i := fun i => rfl
  have hrow : ∀ i, (T *ᵥ w) i = ∑' n, ((T ^ (n + 1)).mulVec c) i := by
    intro i
    have hmul : ∀ j, T i j * w j
        = ∑' n, T i j * (((T ^ n).mulVec c) j) := by
      intro j
      rw [hw_eq j, tsum_mul_left]
    calc (T *ᵥ w) i
        = ∑ j, T i j * w j := rfl
      _ = ∑ j, ∑' n, T i j * (((T ^ n).mulVec c) j) :=
          Finset.sum_congr rfl (fun j _ => hmul j)
      _ = ∑' n, ∑ j, T i j * (((T ^ n).mulVec c) j) :=
          sum_tsum_swap (fun j n => T i j * (((T ^ n).mulVec c) j))
            (fun j => (hsumE c j).mul_left _) Finset.univ
      _ = ∑' n, ((T ^ (n + 1)).mulVec c) i := by
          have heq : (fun n => ∑ j, T i j * (((T ^ n).mulVec c) j))
              = (fun n => ((T ^ (n + 1)).mulVec c) i) := by
            funext n
            have h1 : ∑ j, T i j * (((T ^ n).mulVec c) j)
                = (T *ᵥ ((T ^ n).mulVec c)) i := rfl
            have h2 : T * T ^ n = T ^ (n + 1) := (pow_succ' T n).symm
            rw [h1, Matrix.mulVec_mulVec, h2]
          rw [heq]
  have hfix : w = T *ᵥ w + c := by
    funext i
    simp only [Pi.add_apply]
    rw [hw_eq i, Summable.tsum_eq_zero_add (hsumE c i), pow_zero,
      Matrix.one_mulVec, hrow i]
    exact add_comm _ _
  have hdiff : ∀ k (y0 : S → ℝ), (fun y => T *ᵥ y + c)^[k] y0 - w
      = (T ^ k).mulVec (y0 - w) := by
    intro k
    induction k with
    | zero =>
      intro y0
      rw [Function.iterate_zero_apply, pow_zero, Matrix.one_mulVec]
    | succ k ih =>
      intro y0
      have hps : T ^ k.succ = T * T ^ k := pow_succ' T k
      have hsplit : (fun y => T *ᵥ y + c)^[k] y0
          = ((fun y => T *ᵥ y + c)^[k] y0 - w) + w :=
        (sub_add_cancel _ _).symm
      simp only [Function.iterate_succ_apply']
      rw [hsplit, ih y0, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← hps,
        add_assoc, ← hfix, add_sub_cancel_right]
  have hlim : ∀ y0 : S → ℝ, Filter.Tendsto
      (fun k : ℕ => (fun y => T *ᵥ y + c)^[k] y0)
      Filter.atTop (𝓝 w) := by
    intro y0
    have h2 : Filter.Tendsto (fun k => (fun y => T *ᵥ y + c)^[k] y0 - w)
        Filter.atTop (𝓝 0) := by
      have heq : (fun k => (fun y => T *ᵥ y + c)^[k] y0 - w)
          = (fun k => (T ^ k).mulVec (y0 - w)) :=
        funext (fun k => hdiff k y0)
      rw [heq, tendsto_pi_nhds]
      intro i
      change Filter.Tendsto (fun k => ((T ^ k).mulVec (y0 - w)) i)
        Filter.atTop (𝓝 ((0 : S → ℝ) i))
      simp only [Pi.zero_apply]
      exact Summable.tendsto_atTop_zero (hsumE (y0 - w) i)
    have hconst : Filter.Tendsto (fun _ : ℕ => w) Filter.atTop (𝓝 w) :=
      tendsto_const_nhds
    have h3 := h2.add hconst
    simpa only [sub_add_cancel, zero_add] using h3
  refine ⟨w, ⟨hfix, hlim⟩, ?_⟩
  intro y hy
  have hfy : (fun y => T *ᵥ y + c) y = y := hy.1.symm
  have hit : ∀ k, (fun y => T *ᵥ y + c)^[k] y = y :=
    fun k => Function.iterate_fixed hfy k
  have hconst : (fun k : ℕ => (fun y => T *ᵥ y + c)^[k] y) = fun _ => y :=
    funext hit
  have hy_lim : Filter.Tendsto (fun k : ℕ => (fun y => T *ᵥ y + c)^[k] y)
      Filter.atTop (𝓝 y) := by
    rw [hconst]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hy_lim (hlim y)

/-- **Convergence of the MultiCens multilayer centralities.** On a multilayer
network with `L` layers over `n` genes (`N = n * L` gene-tissue nodes, indexed
here by `Fin n × Fin L`), let the supra-adjacency matrix split as `M = A + C`
with `A` block-diagonal (within-layer edges) and `C` having zero diagonal
blocks (between-layer edges), entrywise nonnegative, with `ρ(M) ≤ 1`. For
damping `0 ≤ p < 1`, each of the seven fixed-point equations below — versatility
`x`, local centrality `l`, per-layer local centrality `lᵢ`, global centrality `g`
(given `l`), layer-specific centrality `gᵢ` (given `lᵢ`), local-set centrality
`s` and query-set centrality `q` (given `s`) — has a unique solution, and its
defining iteration `y ↦ p * B * y + c` converges to that solution from any
starting vector.

The hypotheses `0 < n` and `0 < L` (nonempty gene set and tissue set) and the
block structure of `A` and `C` are the page's setup, made explicit. The source's
Theorem 1 asserts convergence of the centralities of Eqs 5-10 for an undirected
network, and its proof takes `A + C` to be row stochastic; the hypothesis
`ρ(M) ≤ 1`, the versatility equation and uniqueness make this statement a more
general form of it.

Source: T. Kumar, R. Sethuraman, S. Mitra, B. Ravindran, M. Narayanan,
"MultiCens: Multilayer network centrality measures to uncover molecular
mediators of tissue-tissue communication", PLoS Computational Biology (2023),
Methods Eqs. 1-10, Lemmas 1-4 and Theorem 1 (convergence),
https://doi.org/10.1371/journal.pcbi.1011022. -/
public theorem multicens_convergence
    (n L : ℕ) (hn : 0 < n) (hL : 0 < L)
    (A C : Matrix (Fin n × Fin L) (Fin n × Fin L) ℝ)
    (hA_nonneg : ∀ x y, 0 ≤ A x y)
    (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hA_block : ∀ x y, x.2 ≠ y.2 → A x y = 0)
    (hC_block : ∀ x y, x.2 = y.2 → C x y = 0)
    (hρ : matrixSpectralRadius (A + C) ≤ 1)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    (∃! x : Fin n × Fin L → ℝ,
      (x = p • ((A + C) *ᵥ x) +
        ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L) ∧
      (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
        (fun k : ℕ => (fun y => p • ((A + C) *ᵥ y) +
          ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L)^[k] y0)
        Filter.atTop (𝓝 x))) ∧
    (∃! l : Fin n × Fin L → ℝ,
      (l = p • (A *ᵥ l) + ((1 - p) / (n : ℝ)) • allOnesVec n L) ∧
      (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
        (fun k : ℕ => (fun y => p • (A *ᵥ y) +
          ((1 - p) / (n : ℝ)) • allOnesVec n L)^[k] y0)
        Filter.atTop (𝓝 l))) ∧
    (∀ i : Fin L, ∃! li : Fin n × Fin L → ℝ,
      (li = p • ((colBlockZero n L A i) *ᵥ li) +
        ((1 - p) / (n : ℝ)) • layerIndicator n L i) ∧
      (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
        (fun k : ℕ => (fun y => p • ((colBlockZero n L A i) *ᵥ y) +
          ((1 - p) / (n : ℝ)) • layerIndicator n L i)^[k] y0)
        Filter.atTop (𝓝 li))) ∧
    (∀ l : Fin n × Fin L → ℝ,
      l = p • (A *ᵥ l) + ((1 - p) / (n : ℝ)) • allOnesVec n L →
      ∃! g : Fin n × Fin L → ℝ,
        (g = p • (((A + C) *ᵥ g) + (C *ᵥ l)) +
          ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L) ∧
        (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
          (fun k : ℕ => (fun y => p • (((A + C) *ᵥ y) + (C *ᵥ l)) +
            ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L)^[k] y0)
          Filter.atTop (𝓝 g))) ∧
    (∀ (i : Fin L) (li : Fin n × Fin L → ℝ),
      li = p • ((colBlockZero n L A i) *ᵥ li) +
        ((1 - p) / (n : ℝ)) • layerIndicator n L i →
      ∃! gi : Fin n × Fin L → ℝ,
        (gi = p • (((A + C) *ᵥ gi) + (C *ᵥ li)) +
          ((1 - p) / ((n * L : ℕ) : ℝ)) • layerIndicator n L i) ∧
        (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
          (fun k : ℕ => (fun y => p • (((A + C) *ᵥ y) + (C *ᵥ li)) +
            ((1 - p) / ((n * L : ℕ) : ℝ)) • layerIndicator n L i)^[k] y0)
          Filter.atTop (𝓝 gi))) ∧
    (∀ (i : Fin L) (Q : Finset (Fin n)), ∃! s : Fin n × Fin L → ℝ,
      (s = p • ((colBlockZero n L A i) *ᵥ s) +
        ((1 - p) / (n : ℝ)) • queryIndicator n L i Q) ∧
      (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
        (fun k : ℕ => (fun y => p • ((colBlockZero n L A i) *ᵥ y) +
          ((1 - p) / (n : ℝ)) • queryIndicator n L i Q)^[k] y0)
        Filter.atTop (𝓝 s))) ∧
    (∀ (i : Fin L) (Q : Finset (Fin n)) (s : Fin n × Fin L → ℝ),
      s = p • ((colBlockZero n L A i) *ᵥ s) +
        ((1 - p) / (n : ℝ)) • queryIndicator n L i Q →
      ∃! q : Fin n × Fin L → ℝ,
        (q = p • (((A + C) *ᵥ q) + (C *ᵥ s)) +
          ((1 - p) / ((n * L : ℕ) : ℝ)) • queryIndicator n L i Q) ∧
        (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
          (fun k : ℕ => (fun y => p • (((A + C) *ᵥ y) + (C *ᵥ s)) +
            ((1 - p) / ((n * L : ℕ) : ℝ)) • queryIndicator n L i Q)^[k] y0)
          Filter.atTop (𝓝 q))) := by
  -- The positivity and block structure are the page's setup; convergence needs
  -- only nonnegativity and the spectral-radius bound.
  have _nonempty : Nonempty (Fin n × Fin L) := ⟨(⟨0, hn⟩, ⟨0, hL⟩)⟩
  have _hA_block := hA_block
  have _hC_block := hC_block
  have hρ' : spectralRadius ℂ ((A + C).map Complex.ofReal) ≤ 1 := by
    have hmap : (A + C).map (algebraMap ℝ ℂ)
        = (A + C).map Complex.ofReal := rfl
    simpa only [matrixSpectralRadius, hmap] using hρ
  have hAC_nonneg : ∀ x y, 0 ≤ (A + C) x y :=
    fun x y => add_nonneg (hA_nonneg x y) (hC_nonneg x y)
  have hAle : ∀ x y, A x y ≤ (A + C) x y := by
    intro x y
    change A x y ≤ A x y + C x y
    exact le_add_of_nonneg_right (hC_nonneg x y)
  have hcol_nonneg : ∀ (i : Fin L) (x y),
      0 ≤ colBlockZero n L A i x y := by
    intro i x y
    simp only [colBlockZero]
    split_ifs
    · exact hA_nonneg x y
    · exact le_rfl
  have hcol_le : ∀ (i : Fin L) (x y),
      colBlockZero n L A i x y ≤ A x y := by
    intro i x y
    simp only [colBlockZero]
    split_ifs
    · exact le_rfl
    · exact hA_nonneg x y
  have hρAC : spectralRadius ℂ ((p • (A + C)).map Complex.ofReal) < 1 :=
    spectralRadius_map_smul_lt_one (A + C) (A + C) hAC_nonneg hAC_nonneg
      (fun x y => le_rfl) hρ' p hp0 hp1
  have hρA : spectralRadius ℂ ((p • A).map Complex.ofReal) < 1 :=
    spectralRadius_map_smul_lt_one A (A + C) hA_nonneg hAC_nonneg hAle hρ' p
      hp0 hp1
  have hρcol : ∀ i,
      spectralRadius ℂ ((p • colBlockZero n L A i).map Complex.ofReal) < 1 :=
    fun i => spectralRadius_map_smul_lt_one (colBlockZero n L A i) (A + C)
      (hcol_nonneg i) hAC_nonneg (fun x y => le_trans (hcol_le i x y) (hAle x y))
      hρ' p hp0 hp1
  have hvers : ∃! x : Fin n × Fin L → ℝ,
      (x = p • ((A + C) *ᵥ x) +
        ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L) ∧
      (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
        (fun k : ℕ => (fun y => p • ((A + C) *ᵥ y) +
          ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L)^[k] y0)
        Filter.atTop (𝓝 x)) := by
    obtain ⟨x, hxPQ, hxuniq⟩ := affine_iter_convergence (p • (A + C)) hρAC
      (((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L)
    have hx_fix : x = p • ((A + C) *ᵥ x)
        + ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L := by
      have h := hxPQ.1
      rw [Matrix.smul_mulVec] at h
      exact h
    have hfunx : (fun y => (p • (A + C)) *ᵥ y
          + ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L)
        = (fun y => p • ((A + C) *ᵥ y)
          + ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L) := by
      funext y
      rw [Matrix.smul_mulVec]
    have hx_lim : ∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
        (fun k : ℕ => (fun y => p • ((A + C) *ᵥ y) +
          ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L)^[k] y0)
        Filter.atTop (𝓝 x) := by
      intro y0
      rw [← hfunx]
      exact hxPQ.2 y0
    have hx_uniq : ∀ y : Fin n × Fin L → ℝ,
        (y = p • ((A + C) *ᵥ y) +
          ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L) ∧
        (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
          (fun k : ℕ => (fun y => p • ((A + C) *ᵥ y) +
            ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L)^[k] y0)
          Filter.atTop (𝓝 y)) →
        y = x := by
      intro y hy
      simp only [← Matrix.smul_mulVec] at hy
      exact hxuniq y hy
    exact ⟨x, ⟨hx_fix, hx_lim⟩, hx_uniq⟩
  have hloc : ∃! l : Fin n × Fin L → ℝ,
      (l = p • (A *ᵥ l) + ((1 - p) / (n : ℝ)) • allOnesVec n L) ∧
      (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
        (fun k : ℕ => (fun y => p • (A *ᵥ y) +
          ((1 - p) / (n : ℝ)) • allOnesVec n L)^[k] y0)
        Filter.atTop (𝓝 l)) := by
    obtain ⟨l, hlPQ, hluniq⟩ := affine_iter_convergence (p • A) hρA
      (((1 - p) / (n : ℝ)) • allOnesVec n L)
    have hl_fix : l = p • (A *ᵥ l)
        + ((1 - p) / (n : ℝ)) • allOnesVec n L := by
      have h := hlPQ.1
      rw [Matrix.smul_mulVec] at h
      exact h
    have hfunl : (fun y => (p • A) *ᵥ y
          + ((1 - p) / (n : ℝ)) • allOnesVec n L)
        = (fun y => p • (A *ᵥ y)
          + ((1 - p) / (n : ℝ)) • allOnesVec n L) := by
      funext y
      rw [Matrix.smul_mulVec]
    have hl_lim : ∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
        (fun k : ℕ => (fun y => p • (A *ᵥ y) +
          ((1 - p) / (n : ℝ)) • allOnesVec n L)^[k] y0)
        Filter.atTop (𝓝 l) := by
      intro y0
      rw [← hfunl]
      exact hlPQ.2 y0
    have hl_uniq : ∀ y : Fin n × Fin L → ℝ,
        (y = p • (A *ᵥ y) +
          ((1 - p) / (n : ℝ)) • allOnesVec n L) ∧
        (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
          (fun k : ℕ => (fun y => p • (A *ᵥ y) +
            ((1 - p) / (n : ℝ)) • allOnesVec n L)^[k] y0)
          Filter.atTop (𝓝 y)) →
        y = l := by
      intro y hy
      simp only [← Matrix.smul_mulVec] at hy
      exact hluniq y hy
    exact ⟨l, ⟨hl_fix, hl_lim⟩, hl_uniq⟩
  have hper : ∀ i : Fin L, ∃! li : Fin n × Fin L → ℝ,
      (li = p • ((colBlockZero n L A i) *ᵥ li) +
        ((1 - p) / (n : ℝ)) • layerIndicator n L i) ∧
      (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
        (fun k : ℕ => (fun y => p • ((colBlockZero n L A i) *ᵥ y) +
          ((1 - p) / (n : ℝ)) • layerIndicator n L i)^[k] y0)
        Filter.atTop (𝓝 li)) := by
    intro i
    obtain ⟨li, hliPQ, hliuniq⟩ :=
      affine_iter_convergence (p • colBlockZero n L A i) (hρcol i)
        (((1 - p) / (n : ℝ)) • layerIndicator n L i)
    have hli_fix : li = p • ((colBlockZero n L A i) *ᵥ li)
        + ((1 - p) / (n : ℝ)) • layerIndicator n L i := by
      have h := hliPQ.1
      rw [Matrix.smul_mulVec] at h
      exact h
    have hfunli : (fun y => (p • colBlockZero n L A i) *ᵥ y
          + ((1 - p) / (n : ℝ)) • layerIndicator n L i)
        = (fun y => p • ((colBlockZero n L A i) *ᵥ y)
          + ((1 - p) / (n : ℝ)) • layerIndicator n L i) := by
      funext y
      rw [Matrix.smul_mulVec]
    have hli_lim : ∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
        (fun k : ℕ => (fun y => p • ((colBlockZero n L A i) *ᵥ y) +
          ((1 - p) / (n : ℝ)) • layerIndicator n L i)^[k] y0)
        Filter.atTop (𝓝 li) := by
      intro y0
      rw [← hfunli]
      exact hliPQ.2 y0
    have hli_uniq : ∀ y : Fin n × Fin L → ℝ,
        (y = p • ((colBlockZero n L A i) *ᵥ y) +
          ((1 - p) / (n : ℝ)) • layerIndicator n L i) ∧
        (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
          (fun k : ℕ => (fun y => p • ((colBlockZero n L A i) *ᵥ y) +
            ((1 - p) / (n : ℝ)) • layerIndicator n L i)^[k] y0)
          Filter.atTop (𝓝 y)) →
        y = li := by
      intro y hy
      simp only [← Matrix.smul_mulVec] at hy
      exact hliuniq y hy
    exact ⟨li, ⟨hli_fix, hli_lim⟩, hli_uniq⟩
  have hglob : ∀ l : Fin n × Fin L → ℝ,
      l = p • (A *ᵥ l) + ((1 - p) / (n : ℝ)) • allOnesVec n L →
      ∃! g : Fin n × Fin L → ℝ,
        (g = p • (((A + C) *ᵥ g) + (C *ᵥ l)) +
          ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L) ∧
        (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
          (fun k : ℕ => (fun y => p • (((A + C) *ᵥ y) + (C *ᵥ l)) +
            ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L)^[k] y0)
          Filter.atTop (𝓝 g)) := by
    intro l _
    obtain ⟨g, hgPQ, hgunq⟩ := affine_iter_convergence (p • (A + C)) hρAC
      (p • (C *ᵥ l) + ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L)
    have hg_fix : g = p • (((A + C) *ᵥ g) + (C *ᵥ l)) +
        ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L := by
      have h := hgPQ.1
      rw [Matrix.smul_mulVec] at h
      rw [smul_add, add_assoc]
      exact h
    have hfung : (fun y => (p • (A + C)) *ᵥ y +
          (p • (C *ᵥ l) + ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L))
        = (fun y => p • (((A + C) *ᵥ y) + (C *ᵥ l)) +
          ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L) := by
      funext y
      rw [Matrix.smul_mulVec, smul_add, add_assoc]
    have hg_lim : ∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
        (fun k : ℕ => (fun y => p • (((A + C) *ᵥ y) + (C *ᵥ l)) +
          ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L)^[k] y0)
        Filter.atTop (𝓝 g) := by
      intro y0
      rw [← hfung]
      exact hgPQ.2 y0
    have hg_uniq : ∀ y : Fin n × Fin L → ℝ,
        (y = p • (((A + C) *ᵥ y) + (C *ᵥ l)) +
          ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L) ∧
        (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
          (fun k : ℕ => (fun y => p • (((A + C) *ᵥ y) + (C *ᵥ l)) +
            ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L)^[k] y0)
          Filter.atTop (𝓝 y)) →
        y = g := by
      intro y hy
      have hP : y = (p • (A + C)) *ᵥ y +
          (p • (C *ᵥ l) + ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L) := by
        rw [Matrix.smul_mulVec, ← add_assoc, ← smul_add]
        exact hy.1
      have hQ : ∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
          (fun k : ℕ => (fun y => (p • (A + C)) *ᵥ y +
            (p • (C *ᵥ l)
              + ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L))^[k] y0)
          Filter.atTop (𝓝 y) := by
        rw [hfung]
        exact hy.2
      exact hgunq y ⟨hP, hQ⟩
    exact ⟨g, ⟨hg_fix, hg_lim⟩, hg_uniq⟩
  have hlayer : ∀ (i : Fin L) (li : Fin n × Fin L → ℝ),
      li = p • ((colBlockZero n L A i) *ᵥ li) +
        ((1 - p) / (n : ℝ)) • layerIndicator n L i →
      ∃! gi : Fin n × Fin L → ℝ,
        (gi = p • (((A + C) *ᵥ gi) + (C *ᵥ li)) +
          ((1 - p) / ((n * L : ℕ) : ℝ)) • layerIndicator n L i) ∧
        (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
          (fun k : ℕ => (fun y => p • (((A + C) *ᵥ y) + (C *ᵥ li)) +
            ((1 - p) / ((n * L : ℕ) : ℝ)) • layerIndicator n L i)^[k] y0)
          Filter.atTop (𝓝 gi)) := by
    intro i li _
    obtain ⟨gi, hgiPQ, hgiuniq⟩ := affine_iter_convergence (p • (A + C)) hρAC
      (p • (C *ᵥ li) + ((1 - p) / ((n * L : ℕ) : ℝ)) • layerIndicator n L i)
    have hgi_fix : gi = p • (((A + C) *ᵥ gi) + (C *ᵥ li)) +
        ((1 - p) / ((n * L : ℕ) : ℝ)) • layerIndicator n L i := by
      have h := hgiPQ.1
      rw [Matrix.smul_mulVec] at h
      rw [smul_add, add_assoc]
      exact h
    have hfungi : (fun y => (p • (A + C)) *ᵥ y +
          (p • (C *ᵥ li) + ((1 - p) / ((n * L : ℕ) : ℝ)) • layerIndicator n L i))
        = (fun y => p • (((A + C) *ᵥ y) + (C *ᵥ li)) +
          ((1 - p) / ((n * L : ℕ) : ℝ)) • layerIndicator n L i) := by
      funext y
      rw [Matrix.smul_mulVec, smul_add, add_assoc]
    have hgi_lim : ∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
        (fun k : ℕ => (fun y => p • (((A + C) *ᵥ y) + (C *ᵥ li)) +
          ((1 - p) / ((n * L : ℕ) : ℝ)) • layerIndicator n L i)^[k] y0)
        Filter.atTop (𝓝 gi) := by
      intro y0
      rw [← hfungi]
      exact hgiPQ.2 y0
    have hgi_uniq : ∀ y : Fin n × Fin L → ℝ,
        (y = p • (((A + C) *ᵥ y) + (C *ᵥ li)) +
          ((1 - p) / ((n * L : ℕ) : ℝ)) • layerIndicator n L i) ∧
        (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
          (fun k : ℕ => (fun y => p • (((A + C) *ᵥ y) + (C *ᵥ li)) +
            ((1 - p) / ((n * L : ℕ) : ℝ)) • layerIndicator n L i)^[k] y0)
          Filter.atTop (𝓝 y)) →
        y = gi := by
      intro y hy
      have hP : y = (p • (A + C)) *ᵥ y +
          (p • (C *ᵥ li) + ((1 - p) / ((n * L : ℕ) : ℝ)) • layerIndicator n L i) := by
        rw [Matrix.smul_mulVec, ← add_assoc, ← smul_add]
        exact hy.1
      have hQ : ∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
          (fun k : ℕ => (fun y => (p • (A + C)) *ᵥ y +
            (p • (C *ᵥ li)
              + ((1 - p) / ((n * L : ℕ) : ℝ)) • layerIndicator n L i))^[k] y0)
          Filter.atTop (𝓝 y) := by
        rw [hfungi]
        exact hy.2
      exact hgiuniq y ⟨hP, hQ⟩
    exact ⟨gi, ⟨hgi_fix, hgi_lim⟩, hgi_uniq⟩
  have hlocalset : ∀ (i : Fin L) (Q : Finset (Fin n)),
      ∃! s : Fin n × Fin L → ℝ,
      (s = p • ((colBlockZero n L A i) *ᵥ s) +
        ((1 - p) / (n : ℝ)) • queryIndicator n L i Q) ∧
      (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
        (fun k : ℕ => (fun y => p • ((colBlockZero n L A i) *ᵥ y) +
          ((1 - p) / (n : ℝ)) • queryIndicator n L i Q)^[k] y0)
        Filter.atTop (𝓝 s)) := by
    intro i Q
    obtain ⟨s, hsPQ, hsuniq⟩ :=
      affine_iter_convergence (p • colBlockZero n L A i) (hρcol i)
        (((1 - p) / (n : ℝ)) • queryIndicator n L i Q)
    have hs_fix : s = p • ((colBlockZero n L A i) *ᵥ s)
        + ((1 - p) / (n : ℝ)) • queryIndicator n L i Q := by
      have h := hsPQ.1
      rw [Matrix.smul_mulVec] at h
      exact h
    have hfuns : (fun y => (p • colBlockZero n L A i) *ᵥ y
          + ((1 - p) / (n : ℝ)) • queryIndicator n L i Q)
        = (fun y => p • ((colBlockZero n L A i) *ᵥ y)
          + ((1 - p) / (n : ℝ)) • queryIndicator n L i Q) := by
      funext y
      rw [Matrix.smul_mulVec]
    have hs_lim : ∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
        (fun k : ℕ => (fun y => p • ((colBlockZero n L A i) *ᵥ y) +
          ((1 - p) / (n : ℝ)) • queryIndicator n L i Q)^[k] y0)
        Filter.atTop (𝓝 s) := by
      intro y0
      rw [← hfuns]
      exact hsPQ.2 y0
    have hs_uniq : ∀ y : Fin n × Fin L → ℝ,
        (y = p • ((colBlockZero n L A i) *ᵥ y) +
          ((1 - p) / (n : ℝ)) • queryIndicator n L i Q) ∧
        (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
          (fun k : ℕ => (fun y => p • ((colBlockZero n L A i) *ᵥ y) +
            ((1 - p) / (n : ℝ)) • queryIndicator n L i Q)^[k] y0)
          Filter.atTop (𝓝 y)) →
        y = s := by
      intro y hy
      simp only [← Matrix.smul_mulVec] at hy
      exact hsuniq y hy
    exact ⟨s, ⟨hs_fix, hs_lim⟩, hs_uniq⟩
  have hquery : ∀ (i : Fin L) (Q : Finset (Fin n)) (s : Fin n × Fin L → ℝ),
      s = p • ((colBlockZero n L A i) *ᵥ s) +
        ((1 - p) / (n : ℝ)) • queryIndicator n L i Q →
      ∃! q : Fin n × Fin L → ℝ,
        (q = p • (((A + C) *ᵥ q) + (C *ᵥ s)) +
          ((1 - p) / ((n * L : ℕ) : ℝ)) • queryIndicator n L i Q) ∧
        (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
          (fun k : ℕ => (fun y => p • (((A + C) *ᵥ y) + (C *ᵥ s)) +
            ((1 - p) / ((n * L : ℕ) : ℝ)) • queryIndicator n L i Q)^[k] y0)
          Filter.atTop (𝓝 q)) := by
    intro i Q s _
    obtain ⟨q, hqPQ, hquniq⟩ := affine_iter_convergence (p • (A + C)) hρAC
      (p • (C *ᵥ s) + ((1 - p) / ((n * L : ℕ) : ℝ)) • queryIndicator n L i Q)
    have hq_fix : q = p • (((A + C) *ᵥ q) + (C *ᵥ s)) +
        ((1 - p) / ((n * L : ℕ) : ℝ)) • queryIndicator n L i Q := by
      have h := hqPQ.1
      rw [Matrix.smul_mulVec] at h
      rw [smul_add, add_assoc]
      exact h
    have hfunq : (fun y => (p • (A + C)) *ᵥ y +
          (p • (C *ᵥ s) + ((1 - p) / ((n * L : ℕ) : ℝ)) • queryIndicator n L i Q))
        = (fun y => p • (((A + C) *ᵥ y) + (C *ᵥ s)) +
          ((1 - p) / ((n * L : ℕ) : ℝ)) • queryIndicator n L i Q) := by
      funext y
      rw [Matrix.smul_mulVec, smul_add, add_assoc]
    have hq_lim : ∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
        (fun k : ℕ => (fun y => p • (((A + C) *ᵥ y) + (C *ᵥ s)) +
          ((1 - p) / ((n * L : ℕ) : ℝ)) • queryIndicator n L i Q)^[k] y0)
        Filter.atTop (𝓝 q) := by
      intro y0
      rw [← hfunq]
      exact hqPQ.2 y0
    have hq_uniq : ∀ y : Fin n × Fin L → ℝ,
        (y = p • (((A + C) *ᵥ y) + (C *ᵥ s)) +
          ((1 - p) / ((n * L : ℕ) : ℝ)) • queryIndicator n L i Q) ∧
        (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
          (fun k : ℕ => (fun y => p • (((A + C) *ᵥ y) + (C *ᵥ s)) +
            ((1 - p) / ((n * L : ℕ) : ℝ)) • queryIndicator n L i Q)^[k] y0)
          Filter.atTop (𝓝 y)) →
        y = q := by
      intro y hy
      have hP : y = (p • (A + C)) *ᵥ y +
          (p • (C *ᵥ s) + ((1 - p) / ((n * L : ℕ) : ℝ)) • queryIndicator n L i Q) := by
        rw [Matrix.smul_mulVec, ← add_assoc, ← smul_add]
        exact hy.1
      have hQ : ∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
          (fun k : ℕ => (fun y => (p • (A + C)) *ᵥ y +
            (p • (C *ᵥ s)
              + ((1 - p) / ((n * L : ℕ) : ℝ)) • queryIndicator n L i Q))^[k] y0)
          Filter.atTop (𝓝 y) := by
        rw [hfunq]
        exact hy.2
      exact hquniq y ⟨hP, hQ⟩
    exact ⟨q, ⟨hq_fix, hq_lim⟩, hq_uniq⟩
  exact ⟨hvers, hloc, hper, hglob, hlayer, hlocalset, hquery⟩

end SpectralBound

end WantedExt.Biology.MultilayerPageRankWanted
