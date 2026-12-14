/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MetzlerPerron
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The spectral bound of a Metzler matrix

A real square matrix `W` is *Metzler* when its off-diagonal entries are nonnegative. When its
off-diagonal support is strongly connected, `MathlibExt.LinearAlgebra.Matrix.MetzlerPerron` gives
its Perron root, a real eigenvalue with an eigenvector of positive entries that bounds the real
part of every complex eigenvalue. This file treats Metzler matrices without that hypothesis: the
largest real part of a complex eigenvalue, the spectral bound, is still a real eigenvalue, and it
has an eigenvector with nonnegative entries.

## Main results

* `re_le_of_mem_spectrum_of_le`: if a Metzler matrix `W` lies entrywise below a matrix `V` with
  a left eigenvector `u` of positive entries, `uᵀ V = s uᵀ`, then every complex eigenvalue `μ` of
  `W` has `Re μ ≤ s`.
* `exists_nonneg_eigenvector_of_metzler`: on a nonempty finite index type, a Metzler matrix `W` has
  a real eigenvalue `r` with an eigenvector of nonnegative entries summing to one such that
  every complex eigenvalue `μ` of `W` has `Re μ ≤ r`.
* `isGreatest_re_spectrum_of_metzler`: such an `r` is the greatest real part of a complex
  eigenvalue of `W`.
* `IsSupportIrreducible.of_subsingleton`: a matrix on an index type with at most one element is
  support-irreducible, for entries in any type with a zero.

## Implementation notes

The proof perturbs `W` to `W + ε J`, with `J` the matrix of ones, whose off-diagonal entries are
positive, takes its Perron root and normalized Perron vector, and passes to the limit along a
subsequence as `ε → 0`, by compactness of the standard simplex. The bound on the spectrum of `W`
holds before the limit, by `re_le_of_mem_spectrum_of_le` for the positive left Perron vector of
`W + ε J`, so no continuity of eigenvalues is needed.
-/

@[expose] public section

open Filter Topology
open scoped Matrix

namespace MetaMathlibExt.Matrix

variable {ι : Type*} [Fintype ι]

-- Membership in the complex spectrum of a real matrix, as the vanishing of a determinant.
private theorem mem_spectrum_iff_det' [DecidableEq ι] {A : Matrix ι ι ℝ} {μ : ℂ} :
    μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) ↔
      (μ • (1 : Matrix ι ι ℂ) - A.map Complex.ofReal).det = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one]
  rfl

/-- **A dominating matrix with a positive left eigenvector bounds the spectrum.** Let `W` and `V`
be real square matrices on a finite index type such that the off-diagonal entries of `W` are
nonnegative and `W i j ≤ V i j` for all `i, j`, and let `u` be a vector with positive entries and
`uᵀ V = s uᵀ`. Then every complex eigenvalue `μ` of `W` (a point of the spectrum of its
complexification) has `Re μ ≤ s`.

Source: derived here. -/
theorem re_le_of_mem_spectrum_of_le [DecidableEq ι] {W V : Matrix ι ι ℝ}
    (hW : ∀ i j, i ≠ j → 0 ≤ W i j) (hWV : ∀ i j, W i j ≤ V i j) {s : ℝ} {u : ι → ℝ}
    (hu : ∀ i, 0 < u i) (huV : u ᵥ* V = s • u) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (W.map (algebraMap ℝ ℂ))) : μ.re ≤ s := by
  obtain ⟨w, hw0, hw⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 (mem_spectrum_iff_det'.1 hμ)
  -- the eigenvector equation, entrywise
  have heig : ∀ i, μ * w i = ∑ j, (W i j : ℂ) * w j := by
    intro i
    have := congrFun hw i
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at this
    rw [this]
    simp [Matrix.mulVec, dotProduct]
  set c : ℝ := ∑ j, |W j j| with hc
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun j _ => abs_nonneg _
  -- the shifted entries `W i j + c δ_ij` are nonnegative
  set S : Matrix ι ι ℝ := W + c • (1 : Matrix ι ι ℝ) with hS
  have hS0 : ∀ i j, 0 ≤ S i j := by
    intro i j
    by_cases h : i = j
    · subst h
      have : |W i i| ≤ c := Finset.single_le_sum (f := fun j => |W j j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      simp only [hS, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one]
      linarith [neg_abs_le (W i i)]
    · simp [hS, Matrix.one_apply_ne h, hW i j h]
  -- the modulus inequality `‖μ + c‖ ‖w_i‖ ≤ ∑_j S_ij ‖w_j‖ ≤ ∑_j (V_ij + c δ_ij) ‖w_j‖`
  have hmod : ∀ i, ‖μ + c‖ * ‖w i‖ ≤ ∑ j, (V i j + c * (1 : Matrix ι ι ℝ) i j) * ‖w j‖ := by
    intro i
    have hsum : (μ + c) * w i = ∑ j, (S i j : ℂ) * w j := by
      rw [add_mul, heig i]
      simp only [hS, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add,
        Complex.ofReal_mul, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Matrix.one_apply_ne' hj])
        (by simp)]
      simp
    calc ‖μ + c‖ * ‖w i‖ = ‖∑ j, (S i j : ℂ) * w j‖ := by rw [← norm_mul, hsum]
      _ ≤ ∑ j, ‖(S i j : ℂ) * w j‖ := norm_sum_le _ _
      _ = ∑ j, S i j * ‖w j‖ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS0 i j)]
      _ ≤ ∑ j, (V i j + c * (1 : Matrix ι ι ℝ) i j) * ‖w j‖ := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        simp only [hS, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        linarith [hWV i j]
  -- weight by `u` and use `uᵀ V = s uᵀ`
  set m : ι → ℝ := fun j => ‖w j‖ with hm
  have hpos : 0 < u ⬝ᵥ m := by
    obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by
      by_contra h
      push Not at h
      exact hw0 (funext h)
    refine lt_of_lt_of_le (mul_pos (hu k) (norm_pos_iff.2 hk)) ?_
    exact Finset.single_le_sum (f := fun j => u j * m j)
      (fun j _ => mul_nonneg (hu j).le (norm_nonneg _)) (Finset.mem_univ k)
  have hweighted : ‖μ + c‖ * (u ⬝ᵥ m) ≤ (s + c) * (u ⬝ᵥ m) := by
    calc ‖μ + c‖ * (u ⬝ᵥ m) = ∑ i, u i * (‖μ + c‖ * m i) := by
          simp only [dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i, u i * ∑ j, (V i j + c * (1 : Matrix ι ι ℝ) i j) * m j :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmod i) (hu i).le
      _ = ∑ i, ∑ j, u i * ((V i j + c * (1 : Matrix ι ι ℝ) i j) * m j) := by
          simp only [Finset.mul_sum]
      _ = ∑ j, ∑ i, u i * ((V i j + c * (1 : Matrix ι ι ℝ) i j) * m j) := Finset.sum_comm
      _ = ∑ j, ((u ᵥ* V) j + c * u j) * m j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have h1 : ∑ i, u i * ((V i j + c * (1 : Matrix ι ι ℝ) i j) * m j) =
              (∑ i, u i * V i j) * m j + c * (∑ i, u i * (1 : Matrix ι ι ℝ) i j) * m j := by
            rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          have h2 : ∑ i, u i * (1 : Matrix ι ι ℝ) i j = u j := by
            rw [Finset.sum_eq_single j (fun i _ hi => by simp [Matrix.one_apply_ne hi])
              (by simp)]
            simp
          rw [h1, h2]
          simp only [Matrix.vecMul, dotProduct]
          ring
      _ = (s + c) * (u ⬝ᵥ m) := by
          rw [huV]
          simp only [Pi.smul_apply, smul_eq_mul, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  have hle : ‖μ + c‖ ≤ s + c := le_of_mul_le_mul_right hweighted hpos
  have hre : μ.re + c ≤ ‖μ + c‖ := by
    have := Complex.re_le_norm (μ + c)
    simpa using this
  linarith

-- The vectors with nonnegative entries summing to one.
private def simplexSet (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {v | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1}

private theorem isCompact_simplexSet : IsCompact (simplexSet ι) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : ι => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset ?_ fun v hv i _ => ⟨hv.1 i, ?_⟩
  · have h1 : IsClosed {v : ι → ℝ | ∀ i, 0 ≤ v i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {v : ι → ℝ | ∑ i, v i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  · rw [← hv.2]
    exact Finset.single_le_sum (f := v) (fun j _ => hv.1 j) (Finset.mem_univ i)

-- The Perron data of the perturbation `W + ε J`, with the right Perron vector normalized.
private theorem exists_perron_perturbation [Nonempty ι] {W : Matrix ι ι ℝ}
    (hW : ∀ i j, i ≠ j → 0 ≤ W i j) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℝ) (u v : ι → ℝ), (∀ i, 0 < u i) ∧ v ∈ simplexSet ι ∧
      (W + ε • Matrix.of fun _ _ => (1 : ℝ)) *ᵥ v = r • v ∧
      u ᵥ* (W + ε • Matrix.of fun _ _ => (1 : ℝ)) = r • u := by
  set V := W + ε • Matrix.of fun (_ : ι) (_ : ι) => (1 : ℝ) with hV
  have hVoff : ∀ i j, i ≠ j → 0 < V i j := fun i j h => by
    simp only [hV, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
    linarith [hW i j h]
  have hirr : IsSupportIrreducible V := .of_forall_ne_zero fun i j h => (hVoff i j h).ne'
  obtain ⟨r, u, v, hu, hv, hVv, huV⟩ := hirr.exists_perron fun i j h => (hVoff i j h).le
  have hsum : 0 < ∑ i, v i := Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty
  refine ⟨r, u, (∑ i, v i)⁻¹ • v, hu, ⟨fun i => ?_, ?_⟩, ?_, huV⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hsum.le) (hv i).le
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hsum.ne'
  · rw [Matrix.mulVec_smul, hVv, smul_comm]

-- An eigenvalue with an eigenvector in the simplex is bounded by the sum of the absolute entries.
private theorem abs_le_of_mulVec_eq_smul {V : Matrix ι ι ℝ} {r : ℝ} {v : ι → ℝ}
    (hv : v ∈ simplexSet ι) (hVv : V *ᵥ v = r • v) : |r| ≤ ∑ i, ∑ j, |V i j| := by
  have hr : r = ∑ j, (∑ i, V i j) * v j := by
    have h := congrArg (fun x : ι → ℝ => ∑ i, x i) hVv
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hv.2, mul_one] at h
    rw [← h]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hr]
  calc |∑ j, (∑ i, V i j) * v j| ≤ ∑ j, |(∑ i, V i j) * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ∑ i, |V i j| := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hvj : v j ≤ 1 := by
          rw [← hv.2]
          exact Finset.single_le_sum (f := v) (fun i _ => hv.1 i) (Finset.mem_univ j)
        rw [abs_mul, abs_of_nonneg (hv.1 j)]
        calc |∑ i, V i j| * v j ≤ |∑ i, V i j| * 1 :=
              mul_le_mul_of_nonneg_left hvj (abs_nonneg _)
          _ ≤ ∑ i, |V i j| := by rw [mul_one]; exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, ∑ j, |V i j| := Finset.sum_comm

/-- **The spectral bound of a Metzler matrix is an eigenvalue with a nonnegative eigenvector.** Let
`W` be a real square matrix on a nonempty finite index type whose off-diagonal entries are
nonnegative. Then there are a real number `r` and a vector `v` with nonnegative entries summing to
`1` such that `W v = r v` and every complex eigenvalue `μ` of `W` (a point of the spectrum of its
complexification) has `Re μ ≤ r`.

Source: derived here. -/
theorem exists_nonneg_eigenvector_of_metzler [Nonempty ι] [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : ∀ i j, i ≠ j → 0 ≤ W i j) :
    ∃ (r : ℝ) (v : ι → ℝ), (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 ∧ W *ᵥ v = r • v ∧
      ∀ μ ∈ spectrum ℂ (W.map (algebraMap ℝ ℂ)), μ.re ≤ r := by
  set J : Matrix ι ι ℝ := Matrix.of fun _ _ => (1 : ℝ) with hJ
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hε
  have hεpos : ∀ n, 0 < ε n := fun n => by positivity
  have hεle : ∀ n, ε n ≤ 1 := fun n => by
    simp only [hε]
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  choose r u v hu hv hVv huV using fun n => exists_perron_perturbation hW (hεpos n)
  -- the eigenvalues are bounded
  set C : ℝ := ∑ i, ∑ j, (|W i j| + 1) with hC
  have hrC : ∀ n, r n ∈ Set.Icc (-C) C := by
    intro n
    have h := abs_le_of_mulVec_eq_smul (hv n) (hVv n)
    have hle : ∑ i, ∑ j, |(W + ε n • J) i j| ≤ C := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      simp only [hJ, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        mul_one]
      calc |W i j + ε n| ≤ |W i j| + |ε n| := abs_add_le _ _
        _ ≤ |W i j| + 1 := by rw [abs_of_pos (hεpos n)]; linarith [hεle n]
    exact abs_le.1 (h.trans hle)
  -- a convergent subsequence
  obtain ⟨⟨r₀, v₀⟩, ⟨hr₀, hv₀⟩, φ, hφ, hlim⟩ :=
    (isCompact_Icc.prod isCompact_simplexSet).tendsto_subseq
      (x := fun n => (r n, v n)) fun n => ⟨hrC n, hv n⟩
  have hrlim : Tendsto (fun n => r (φ n)) atTop (𝓝 r₀) := (continuous_fst.tendsto _).comp hlim
  have hvlim : Tendsto (fun n => v (φ n)) atTop (𝓝 v₀) := (continuous_snd.tendsto _).comp hlim
  have hεlim : Tendsto (fun n => ε (φ n)) atTop (𝓝 0) := by
    have h0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    exact h0.comp hφ.tendsto_atTop
  refine ⟨r₀, v₀, hv₀.1, hv₀.2, ?_, fun μ hμ => ?_⟩
  · -- the eigenvector equation passes to the limit
    have hL : Tendsto (fun n => (W + ε (φ n) • J) *ᵥ v (φ n)) atTop (𝓝 (W *ᵥ v₀)) := by
      have hcont : Continuous fun x : ι → ℝ => W *ᵥ x :=
        (Matrix.mulVecLin W).continuous_of_finiteDimensional
      have hcontJ : Continuous fun x : ι → ℝ => J *ᵥ x :=
        (Matrix.mulVecLin J).continuous_of_finiteDimensional
      have h1 : Tendsto (fun n => W *ᵥ v (φ n) + ε (φ n) • (J *ᵥ v (φ n))) atTop
          (𝓝 (W *ᵥ v₀ + (0 : ℝ) • (J *ᵥ v₀))) :=
        ((hcont.tendsto _).comp hvlim).add (hεlim.smul ((hcontJ.tendsto _).comp hvlim))
      rw [zero_smul, add_zero] at h1
      refine h1.congr fun n => ?_
      rw [Matrix.add_mulVec, Matrix.smul_mulVec]
    have hR : Tendsto (fun n => r (φ n) • v (φ n)) atTop (𝓝 (r₀ • v₀)) := hrlim.smul hvlim
    exact tendsto_nhds_unique hL (hR.congr fun n => (hVv (φ n)).symm)
  · -- the bound on the spectrum holds for every perturbation, hence in the limit
    have hle : ∀ n, μ.re ≤ r (φ n) := fun n =>
      re_le_of_mem_spectrum_of_le hW (fun i j => by
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
            mul_one]
          linarith [hεpos (φ n)])
        (hu (φ n)) (huV (φ n)) hμ
    exact ge_of_tendsto' hrlim hle

/-- **The spectral bound of a Metzler matrix is the greatest real part of an eigenvalue.** Let `W`
be a real square matrix on a nonempty finite index type whose off-diagonal entries are
nonnegative. Then there are a real number `r`, the greatest real part of a complex eigenvalue of `W`
(of a point of the spectrum of its complexification), and a vector `v` with nonnegative entries
summing to `1` such that `W v = r v`.

Source: derived here. -/
theorem isGreatest_re_spectrum_of_metzler [Nonempty ι] [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : ∀ i j, i ≠ j → 0 ≤ W i j) :
    ∃ (r : ℝ) (v : ι → ℝ), IsGreatest (Complex.re '' spectrum ℂ (W.map (algebraMap ℝ ℂ))) r ∧
      (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 ∧ W *ᵥ v = r • v := by
  obtain ⟨r, v, hv, hsum, hWv, hbound⟩ := exists_nonneg_eigenvector_of_metzler hW
  have hv0 : v ≠ 0 := fun h => by simp [h] at hsum
  refine ⟨r, v, ⟨⟨(r : ℂ), mem_spectrum_of_mulVec_eq_smul hv0 hWv, by simp⟩, ?_⟩, hv, hsum, hWv⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact hbound μ hμ

omit [Fintype ι] in
/-- **Support irreducibility on at most one index.** Every square matrix `A`, with entries in any
type with a zero, on an index type with at most one element is support-irreducible
(`IsSupportIrreducible`).

Source: derived here. -/
theorem IsSupportIrreducible.of_subsingleton {R : Type*} [Zero R] [Subsingleton ι]
    (A : Matrix ι ι R) : IsSupportIrreducible A := fun i j =>
  Subsingleton.elim i j ▸ .refl

end MetaMathlibExt.Matrix
