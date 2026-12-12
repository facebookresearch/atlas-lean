/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.LevinsNetwork
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Domains.Biology.Epidemiology.NextGenerationMatrix
import MathlibExt.LinearAlgebra.Matrix.PerronFrobenius
import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Combinatorics.Quiver.Path
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Spectral epidemic threshold of the NIMFA equations

The N-intertwined mean-field approximation (NIMFA) of SIS epidemics on a graph, stated as the
network Levins model `LevinsNetwork.IsSolution (β • A) (fun _ => δ)`: the spectral facts about
its colonization matrix `β • A`.

This module proves `nimfa_spectral_threshold` with the pinned statement unchanged:
for a finite connected simple undirected graph on at least two vertices with adjacency matrix
`A`, infection rate `β > 0` and recovery rate `δ > 0`, the adjacency spectral radius `ρ` is a
positive eigenvalue of `A` dominating every eigenvalue in real part, the NIMFA colonization
matrix `β • A` is irreducible, the persistence number of the network Levins model is
`τ * ρ` with `τ = β / δ`, and `ρ = k` for a `k`-regular graph. The proof goes through the
Perron–Frobenius theorem for the irreducible adjacency matrix: its Perron root is the spectral
radius, and the next-generation matrix `(β • A) * (diag δ)⁻¹ = τ • A` has Perron root `τ * ρ`.
The `k`-regular case then follows from the persistence clause and the well-mixed persistence
number `LevinsNetwork.persistenceNumber_of_rowSum`.

Source: B. Prasse and P. Van Mieghem, "Time-dependent solution of the NIMFA equations around
the epidemic threshold", Journal of Mathematical Biology 81 (2020), 1299–1355,
https://doi.org/10.1007/s00285-020-01542-6, Section 1 (`R₀ = ρ(S⁻¹B)` for NIMFA (1), with
`S = δ I` and `B = β A` for homogeneous NIMFA (4)).
-/

@[expose] public section

namespace Domains.Biology.NIMFASpectralThresholdNimfaSpectralThreshold

open Matrix MathlibExt.Biology.Ecology

/-- The spectral radius is at most `r ≥ 0` if every eigenvalue has modulus at most `r`. -/
private theorem spectralRadius_le_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ μ ∈ spectrum ℂ M, ‖μ‖ ≤ r) : spectralRadius ℂ M ≤ ENNReal.ofReal r := by
  refine iSup₂_le fun μ hμ => ?_
  rw [quasispectrum_eq_spectrum_union_zero, Set.mem_union, Set.mem_singleton_iff] at hμ
  rcases hμ with hμ | rfl
  · have h1 : ‖μ‖₊ ≤ r.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr]
      exact h μ hμ
    exact ENNReal.coe_le_coe.2 h1
  · simp

/-- A real eigenvector of `K` gives a complex eigenvalue of the complexified matrix. -/
private theorem mem_spectrum_of_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} {w : ι → ℝ} {c : ℝ} (hw : K *ᵥ w = c • w) (hw0 : w ≠ 0) :
    (c : ℂ) ∈ spectrum ℂ (K.map (algebraMap ℝ ℂ)) := by
  set x : ι → ℂ := fun i => algebraMap ℝ ℂ (w i) with hx
  have hx0 : x ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw0
    simp only [Pi.zero_apply] at hi
    intro hcon
    apply hi
    have hci := congrFun hcon i
    simp only [hx, Pi.zero_apply] at hci
    have hinj : Function.Injective (algebraMap ℝ ℂ) := Complex.ofReal_injective
    have h2 : algebraMap ℝ ℂ (w i) = algebraMap ℝ ℂ 0 := by rw [hci, map_zero]
    exact hinj h2
  have hM : (K.map (algebraMap ℝ ℂ)) *ᵥ x = (c : ℂ) • x := by
    funext i
    simp only [hx, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
    change (∑ j, algebraMap ℝ ℂ (K i j) * algebraMap ℝ ℂ (w j)) =
      algebraMap ℝ ℂ c * algebraMap ℝ ℂ (w i)
    have hi : ∑ j, K i j * w j = c * w i := by
      have h2 := congrFun hw i
      simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using h2
    calc (∑ j, algebraMap ℝ ℂ (K i j) * algebraMap ℝ ℂ (w j))
        = algebraMap ℝ ℂ (∑ j, K i j * w j) := by simp only [← map_mul, ← map_sum]
      _ = algebraMap ℝ ℂ (c * w i) := by rw [hi]
      _ = algebraMap ℝ ℂ c * algebraMap ℝ ℂ (w i) := by rw [map_mul]
  have hmem : x ∈ Module.End.eigenspace (Matrix.toLin' (K.map (algebraMap ℝ ℂ))) (c : ℂ) := by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    exact hM
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨hmem, hx0⟩

/-- Membership in the spectrum is vanishing of the characteristic determinant. -/
private theorem det_eq_zero_of_mem_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} {μ : ℂ} (hμ : μ ∈ spectrum ℂ M) :
    Matrix.det (μ • (1 : Matrix ι ι ℂ) - M) = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one] at hμ
  exact hμ

/-- For an irreducible real matrix, the Perron–Frobenius root is the spectral radius: it is
positive with a positive eigenvector, every eigenvalue has modulus at most it, and it is an
eigenvalue of the complexified matrix. -/
private theorem pf_spectral {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {K : Matrix V V ℝ} (hK : K.IsIrreducible) :
    ∃ r : ℝ, ∃ v : V → ℝ, 0 < r ∧ (∀ i, 0 < v i) ∧ K *ᵥ v = r • v ∧
      spectralRadius ℂ (K.map (algebraMap ℝ ℂ)) = ENNReal.ofReal r ∧
      (∀ μ ∈ spectrum ℂ (K.map (algebraMap ℝ ℂ)), ‖μ‖ ≤ r) ∧
      (r : ℂ) ∈ spectrum ℂ (K.map (algebraMap ℝ ℂ)) := by
  obtain ⟨r, v, hr, hv, hKv, hbound⟩ := hK.perron_frobenius
  have hnorm : ∀ μ ∈ spectrum ℂ (K.map (algebraMap ℝ ℂ)), ‖μ‖ ≤ r :=
    fun μ hμ => hbound μ (det_eq_zero_of_mem_spectrum hμ)
  have hv0 : v ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty V›
    intro hcon
    have hci := congrFun hcon i
    simp only [Pi.zero_apply] at hci
    linarith [hv i]
  have hmem : (r : ℂ) ∈ spectrum ℂ (K.map (algebraMap ℝ ℂ)) :=
    mem_spectrum_of_mulVec_eq hKv hv0
  have hspec : spectralRadius ℂ (K.map (algebraMap ℝ ℂ)) = ENNReal.ofReal r :=
    le_antisymm (spectralRadius_le_ofReal hr.le hnorm)
      (le_spectralRadius_of_smul_le_mulVec hK.nonneg (fun i => (hv i).le) hv0 hr.le
        (le_of_eq hKv.symm))
  exact ⟨r, v, hr, hv, hKv, hspec, hnorm, hmem⟩

open Classical in
/-- The adjacency matrix is entrywise nonnegative. -/
private theorem adjMatrix_nonneg {V : Type*}
    (G : SimpleGraph V) (i j : V) : 0 ≤ G.adjMatrix ℝ i j := by
  simp only [SimpleGraph.adjMatrix_apply]
  split <;> positivity

open Classical in
/-- Adjacent vertices give a positive adjacency entry. -/
private theorem adjMatrix_pos_of_adj {V : Type*}
    {G : SimpleGraph V} {i j : V} (h : G.Adj i j) : 0 < G.adjMatrix ℝ i j := by
  rw [SimpleGraph.adjMatrix_apply]
  split
  · norm_num
  · next hnc => exact absurd h hnc

open Classical in
/-- A graph walk gives a path in the quiver of the adjacency matrix. -/
private noncomputable def walkPath {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u v : V} : G.Walk u v →
    @Quiver.Path V (Matrix.toQuiver (G.adjMatrix ℝ)) u v
  | .nil => @Quiver.Path.nil V (Matrix.toQuiver (G.adjMatrix ℝ)) _
  | .cons h w =>
    letI : Quiver V := Matrix.toQuiver (G.adjMatrix ℝ)
    (Quiver.Hom.toPath (PLift.up (adjMatrix_pos_of_adj h))).comp (walkPath w)

open Classical in
/-- The quiver path of a walk has the same length as the walk. -/
private theorem walkPath_length {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    @Quiver.Path.length V (Matrix.toQuiver (G.adjMatrix ℝ)) _ _ (walkPath w)
      = w.length := by
  let : Quiver V := Matrix.toQuiver (G.adjMatrix ℝ)
  induction w with
  | nil => rfl
  | cons h w ih =>
    simp only [walkPath, Quiver.Path.length_comp, Quiver.Path.length_toPath,
      SimpleGraph.Walk.length_cons, ih]
    omega

open Classical in
/-- The adjacency matrix of a connected graph on at least two vertices is irreducible:
every vertex reaches a distinct vertex and back, giving positive-length quiver paths. -/
private theorem adjMatrix_isIrreducible {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    (G.adjMatrix ℝ).IsIrreducible := by
  let : Quiver V := Matrix.toQuiver (G.adjMatrix ℝ)
  refine ⟨fun i j => adjMatrix_nonneg G i j, fun i j => ?_⟩
  obtain ⟨w⟩ := hG i j
  by_cases hij : i = j
  · subst hij
    obtain ⟨n, hni⟩ : ∃ n, n ≠ i :=
      Fintype.exists_ne_of_one_lt_card (by linarith [hcard]) i
    obtain ⟨w1⟩ := hG i n
    obtain ⟨w2⟩ := hG n i
    have hlen1 : 0 < w1.length := by
      rcases Nat.eq_zero_or_pos w1.length with h0 | hpos
      · exfalso
        rw [SimpleGraph.Walk.length_eq_zero_iff] at h0
        exact (Ne.symm hni) h0.eq
      · exact hpos
    exact ⟨(walkPath w1).comp (walkPath w2), by
      simp only [Quiver.Path.length_comp, walkPath_length]
      omega⟩
  · have hlen : 0 < w.length := by
      rcases Nat.eq_zero_or_pos w.length with h0 | hpos
      · exfalso
        rw [SimpleGraph.Walk.length_eq_zero_iff] at h0
        exact hij h0.eq
      · exact hpos
    exact ⟨walkPath w, by rw [walkPath_length]; exact hlen⟩

/-- A nonnegative matrix with the same positive entries as an irreducible matrix is
irreducible. -/
private theorem isIrreducible_of_pos_iff {V : Type*}
    {A B : Matrix V V ℝ} (hA : A.IsIrreducible)
    (hB : ∀ i j, 0 ≤ B i j) (h : ∀ i j, 0 < B i j ↔ 0 < A i j) : B.IsIrreducible := by
  have hq : toQuiver B = toQuiver A := by
    simp only [toQuiver, h]
  exact ⟨hB, hq ▸ hA.connected⟩

open Classical in
/-- The NIMFA next-generation matrix is the scaled adjacency matrix. -/
private theorem nextGen_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (β δ : ℝ) (hδ : 0 < δ) :
    (β • G.adjMatrix ℝ) * (Matrix.diagonal fun _ : V => δ)⁻¹
      = (β / δ) • G.adjMatrix ℝ := by
  have hinv : (Matrix.diagonal fun _ : V => δ)⁻¹ = Matrix.diagonal fun _ : V => δ⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ hδ.ne'
  rw [hinv]
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  rw [div_eq_mul_inv]
  ring

open Classical in
/-- On a `k`-regular graph, the all-ones vector is an eigenvector of the adjacency matrix. -/
private theorem adjMatrix_mulVec_one_of_regular {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    G.adjMatrix ℝ *ᵥ 1 = (k : ℝ) • 1 := by
  funext i
  have h := SimpleGraph.adjMatrix_mulVec_const_apply_of_regular (α := ℝ) (a := (1 : ℝ))
    hreg (v := i)
  rw [show Function.const V (1 : ℝ) = 1 from funext fun j => rfl, mul_one] at h
  simpa [Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one] using h

end Domains.Biology.NIMFASpectralThresholdNimfaSpectralThreshold

namespace WantedExt.Biology.NIMFASpectralThresholdWanted

open Filter Topology Matrix MathlibExt.Biology.Ecology
open Domains.Biology.NIMFASpectralThresholdNimfaSpectralThreshold

open Classical in
/-- **Spectral epidemic threshold of the NIMFA equations.** For a finite connected simple
undirected graph with at least two vertices and adjacency matrix `A`, infection rate `β > 0` and
recovery rate `δ > 0`, put `τ = β / δ` and let `ρ` be the adjacency spectral radius. Then
`ρ > 0` is an eigenvalue of `A` and every eigenvalue has real part at most `ρ`; the NIMFA
colonization matrix `β • A` is irreducible; the persistence number of the network Levins model
`LevinsNetwork.IsSolution (β • A) (fun _ => δ)`, its basic reproduction number, is `τ * ρ`; and
for a `k`-regular graph `ρ = k`.

The graph has at least two vertices, excluding the connected isolated singleton whose adjacency
spectral radius is zero.

Source: B. Prasse and P. Van Mieghem, "Time-dependent solution of the NIMFA equations around
the epidemic threshold", Journal of Mathematical Biology 81 (2020), 1299–1355,
https://doi.org/10.1007/s00285-020-01542-6, Section 1 (`R₀ = ρ(S⁻¹B)` for NIMFA (1), with
`S = δ I` and `B = β A` for homogeneous NIMFA (4)). -/
public theorem nimfa_spectral_threshold {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (β δ : ℝ) (hβ : 0 < β) (hδ : 0 < δ) :
    let A := G.adjMatrix ℝ
    let C := β • A
    let e := fun _ : V => δ
    let τ := β / δ
    let ρ := (spectralRadius ℂ (A.map (algebraMap ℝ ℂ))).toReal
    (0 < ρ ∧ (ρ : ℂ) ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) ∧
      ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), μ.re ≤ ρ) ∧
    C.IsIrreducible ∧
    LevinsNetwork.persistenceNumber C e = τ * ρ ∧
    (∀ k : ℕ, G.IsRegularOfDegree k → ρ = k)
    := by
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by linarith [hcard])
  intro A C e τ ρ
  have hAirr : A.IsIrreducible := adjMatrix_isIrreducible G hG hcard
  obtain ⟨r, v, hr, hv, hKv, hspec, hnorm, hmem⟩ := pf_spectral hAirr
  have hρ : ρ = r := by
    change (spectralRadius ℂ (A.map (algebraMap ℝ ℂ))).toReal = r
    rw [hspec, ENNReal.toReal_ofReal hr.le]
  have hpers : LevinsNetwork.persistenceNumber C e = τ * ρ := by
    unfold LevinsNetwork.persistenceNumber
      MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
    have hτ : 0 < τ := by
      change 0 < β / δ
      exact div_pos hβ hδ
    have hK0 : C * (Matrix.diagonal e)⁻¹ = τ • A := by
      change (β • A) * (Matrix.diagonal (fun _ : V => δ))⁻¹ = (β / δ) • A
      exact nextGen_eq G β δ hδ
    rw [hK0]
    have hK1irr : (τ • A).IsIrreducible := by
      refine isIrreducible_of_pos_iff hAirr (fun i j => ?_) (fun i j => ?_)
      · show 0 ≤ (τ • A) i j
        rw [Matrix.smul_apply, smul_eq_mul]
        exact mul_nonneg hτ.le (hAirr.nonneg i j)
      · show 0 < (τ • A) i j ↔ 0 < A i j
        rw [Matrix.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left hτ]
    obtain ⟨rK, vK, hrK, hvK, hKvK, hspecK, hnormK, _⟩ := pf_spectral hK1irr
    have hvK0 : vK ≠ 0 := by
      obtain ⟨i⟩ := ‹Nonempty V›
      intro hcon
      have hci := congrFun hcon i
      simp only [Pi.zero_apply] at hci
      linarith [hvK i]
    have hv0 : v ≠ 0 := by
      obtain ⟨i⟩ := ‹Nonempty V›
      intro hcon
      have hci := congrFun hcon i
      simp only [Pi.zero_apply] at hci
      linarith [hv i]
    have hAKv : (τ • A) *ᵥ v = (τ * r) • v := by
      rw [Matrix.smul_mulVec, hKv, smul_smul]
    have hlow : τ * r ≤ rK := by
      have hmemτ := mem_spectrum_of_mulVec_eq hAKv hv0
      have h1 := hnormK _ hmemτ
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hτ.le hr.le)] at h1
      exact h1
    have hAK : A *ᵥ vK = (rK / τ) • vK := by
      have h1 : τ • (A *ᵥ vK) = rK • vK := by
        rw [← Matrix.smul_mulVec]
        exact hKvK
      funext i
      have h1i := congrFun h1 i
      simp only [Pi.smul_apply, smul_eq_mul] at h1i ⊢
      have hτne : τ ≠ 0 := ne_of_gt hτ
      field_simp
      linarith [h1i]
    have hup : rK ≤ τ * r := by
      have hmemτ := mem_spectrum_of_mulVec_eq hAK hvK0
      have h1 := hnorm _ hmemτ
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hrK.le hτ.le)] at h1
      have h2 : rK / τ ≤ r := h1
      rwa [div_le_iff₀ hτ, mul_comm r τ] at h2
    have hrKeq : rK = τ * r := le_antisymm hup hlow
    rw [hspecK, ENNReal.toReal_ofReal hrK.le, hrKeq, hρ]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hρ]
    exact hr
  · rw [hρ]
    exact hmem
  · intro μ hμ
    have h1 : ‖μ‖ ≤ r := hnorm μ hμ
    have h2 : μ.re ≤ ‖μ‖ := Complex.re_le_norm μ
    rw [hρ]
    linarith [h1, h2]
  · change (β • A).IsIrreducible
    refine isIrreducible_of_pos_iff hAirr (fun i j => ?_) (fun i j => ?_)
    · show 0 ≤ (β • A) i j
      rw [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg hβ.le (hAirr.nonneg i j)
    · show 0 < (β • A) i j ↔ 0 < A i j
      rw [Matrix.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left hβ]
  · exact hpers
  · intro k hreg
    have hA1 : A *ᵥ 1 = (k : ℝ) • 1 := adjMatrix_mulVec_one_of_regular hreg
    have hrow : ∀ i, ∑ j, C i j = β * k := by
      intro i
      have hi := congrFun hA1 i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.one_apply,
        mul_one] at hi
      change ∑ j, (β • A) i j = β * k
      simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hi]
    have hCnn : ∀ i j, 0 ≤ C i j := by
      intro i j
      change 0 ≤ (β • A) i j
      rw [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg hβ.le (hAirr.nonneg i j)
    have hsum : LevinsNetwork.persistenceNumber C e = β * k / δ :=
      LevinsNetwork.persistenceNumber_of_rowSum hCnn hrow hδ
    have hτne : τ ≠ 0 := by
      change β / δ ≠ 0
      exact div_ne_zero hβ.ne' hδ.ne'
    rw [hpers] at hsum
    have hρeq : τ * ρ = τ * k := by
      have hτβδ : τ = β / δ := rfl
      rw [hsum, hτβδ]
      simp only [div_eq_mul_inv]
      ring
    exact mul_left_cancel₀ hτne hρeq

end WantedExt.Biology.NIMFASpectralThresholdWanted
