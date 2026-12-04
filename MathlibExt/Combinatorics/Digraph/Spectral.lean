/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Spectral definitions for finite digraphs

This module gives the adjacency matrix over any coefficient type with zero and one, the adjacency
operator on the complex Euclidean vertex space, in/out regularity, and the period. The nontrivial
spectral radius comes from the compression to the orthogonal complement of the peripheral
eigenspaces. For a regular digraph of positive degree, the compression is a restriction.
An `r`-normal digraph admits a spanning orthogonal decomposition into invariant blocks of
dimension at most `r`.

Promoted from this repository's FormalizedPapers formalization of O. Parzanchevski,
*Ramanujan graphs and digraphs*, arXiv:1804.08028v4, Section 2, including Definitions 2.2–2.3.
-/

@[expose] public section

namespace Digraph

open scoped Matrix ComplexConjugate InnerProductSpace Topology NNReal ENNReal
open Finset Module

/-- The adjacency matrix of a digraph, with rows indexed by sources. -/
def adjMatrix {V : Type*} (G : Digraph V) [DecidableRel G.Adj]
    (α : Type*) [Zero α] [One α] : Matrix V V α :=
  Matrix.of fun v w => if G.Adj v w then 1 else 0

/-- An entry of the adjacency matrix records whether the corresponding arc exists. -/
@[simp]
theorem adjMatrix_apply {V : Type*} {α : Type*} (G : Digraph V) [DecidableRel G.Adj]
    [Zero α] [One α] (v w : V) :
    G.adjMatrix α v w = if G.Adj v w then 1 else 0 :=
  rfl

/-- Casting a natural adjacency entry gives the adjacency entry over the target type. -/
theorem natCast_adjMatrix_apply {V : Type*} {α : Type*} (G : Digraph V) [DecidableRel G.Adj]
    [AddMonoidWithOne α] (v w : V) : (G.adjMatrix ℕ v w : α) = G.adjMatrix α v w := by
  by_cases h : G.Adj v w <;> simp [h]

/-- The adjacency operator on the complex Euclidean space of the vertices. -/
noncomputable def adjOperator {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] :
    EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V :=
  letI := Classical.decEq V
  Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) (G.adjMatrix ℂ)

/-- The adjacency operator sums the coordinates at the out-neighbours of a vertex. -/
theorem adjOperator_apply {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (x : EuclideanSpace ℂ V) (v : V) :
    G.adjOperator x v = ∑ w, G.adjMatrix ℂ v w * x w :=
  rfl

/-- A digraph is `k`-regular when every vertex has `k` outgoing and `k` incoming arcs. -/
def IsRegularOfDegree {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  (∀ v, ∑ w, G.adjMatrix ℕ v w = k) ∧ (∀ w, ∑ v, G.adjMatrix ℕ v w = k)

/-- Regularity is characterized by the row and column sums of the adjacency matrix. -/
theorem isRegularOfDegree_iff {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ) :
    G.IsRegularOfDegree k ↔
      (∀ v, ∑ w, G.adjMatrix ℕ v w = k) ∧ (∀ w, ∑ v, G.adjMatrix ℕ v w = k) :=
  Iff.rfl

/-- `G.HasPeriod m` means that `m` is the gcd of the lengths of the closed directed walks.
Positive diagonal entries of an adjacency matrix power detect these walks. -/
def HasPeriod {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (m : ℕ) : Prop :=
  letI := Classical.decEq V
  ∀ d : ℕ, d ∣ m ↔ ∀ (v : V) (l : ℕ), 0 < (G.adjMatrix ℕ ^ l) v v → d ∣ l

/-- `G.HasPeriod m` holds exactly when the divisors of `m` are the common divisors of all closed
directed walk lengths. -/
theorem hasPeriod_iff {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (m : ℕ) :
    G.HasPeriod m ↔ (∀ d : ℕ, d ∣ m ↔ ∀ (v : V) (l : ℕ), 0 < (G.adjMatrix ℕ ^ l) v v → d ∣ l) := by
  unfold HasPeriod
  rw [Subsingleton.elim (Classical.decEq V) (inferInstance : DecidableEq V)]

/-- `L²₀`: the orthogonal complement of the eigenvectors with eigenvalue of absolute value `k`. -/
noncomputable def nontrivialSpace {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ) : Submodule ℂ (EuclideanSpace ℂ V) :=
  (⨆ (z : ℂ) (_ : ‖z‖ = (k : ℝ)), Module.End.eigenspace G.adjOperator.toLinearMap z)ᗮ

/-- The compression of the adjacency operator to `L²₀`. -/
noncomputable def nontrivialOperator {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ) : G.nontrivialSpace k →L[ℂ] G.nontrivialSpace k :=
  (G.nontrivialSpace k).orthogonalProjectionOnto.comp
    (G.adjOperator.comp (G.nontrivialSpace k).subtypeL)

/-- The nontrivial spectral radius `ρ(D)` is the spectral radius of the compression to `L²₀`
(Definition 2.2). -/
noncomputable def nontrivialSpectralRadius {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ) : ℝ :=
  (spectralRadius ℂ (G.nontrivialOperator k)).toReal

/-- `r`-normal (Definition 2.3): `L²` is an orthogonal sum of invariant subspaces of dimension at
most `r`. -/
def IsRNormal {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (r : ℕ) : Prop :=
  ∃ (b : ℕ) (W : Fin b → Submodule ℂ (EuclideanSpace ℂ V)),
    (∀ i, Module.finrank ℂ (W i) ≤ r) ∧
    (⨆ i, W i) = ⊤ ∧
    (∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j, inner ℂ x y = 0) ∧
    (∀ i x, x ∈ W i → G.adjOperator x ∈ W i)

/-- The nontrivial spectral radius is the real-valued spectral radius of the compression. -/
theorem nontrivialSpectralRadius_eq {V : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    G.nontrivialSpectralRadius k = (spectralRadius ℂ (G.nontrivialOperator k)).toReal :=
  rfl

/-- A digraph is `r`-normal exactly when its adjacency operator admits a spanning orthogonal
family of invariant subspaces of dimension at most `r`. -/
theorem isRNormal_iff {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (r : ℕ) :
    G.IsRNormal r ↔ ∃ (b : ℕ) (W : Fin b → Submodule ℂ (EuclideanSpace ℂ V)),
      (∀ i, Module.finrank ℂ (W i) ≤ r) ∧
      (⨆ i, W i) = ⊤ ∧
      (∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j, inner ℂ x y = 0) ∧
      (∀ i x, x ∈ W i → G.adjOperator x ∈ W i) :=
  Iff.rfl

private lemma adjacency_cast_row {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] {k : ℕ} (hG : G.IsRegularOfDegree k)
    (v : V) : ∑ w, (G.adjMatrix ℕ v w : ℝ) = k := by
  exact_mod_cast hG.1 v

private lemma adjacency_cast_col {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] {k : ℕ} (hG : G.IsRegularOfDegree k)
    (w : V) : ∑ v, (G.adjMatrix ℕ v w : ℝ) = k := by
  exact_mod_cast hG.2 w

private lemma adjacency_sq {V : Type*} (G : Digraph V) [DecidableRel G.Adj] (v w : V) :
    (G.adjMatrix ℕ v w : ℝ) ^ 2 = G.adjMatrix ℕ v w := by
  simp only [adjMatrix_apply]
  split <;> norm_num

/-- The adjacency operator of a `k`-regular digraph has norm at most `k`. -/
theorem IsRegularOfDegree.norm_adjOperator_le {V : Type*} [Fintype V]
    {G : Digraph V} [DecidableRel G.Adj] {k : ℕ} (hG : G.IsRegularOfDegree k) :
    ‖G.adjOperator‖ ≤ k := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg _) fun x => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hrow (v : V) :
      ‖(G.adjOperator x) v‖ ^ 2 ≤ (k : ℝ) * ∑ w, (G.adjMatrix ℕ v w : ℝ) * ‖x w‖ ^ 2 := by
    have htri : ‖(G.adjOperator x) v‖ ≤ ∑ w, (G.adjMatrix ℕ v w : ℝ) * ‖x w‖ := by
      simp only [adjOperator_apply, ← natCast_adjMatrix_apply (α := ℂ)]
      calc
        _ ≤ ∑ w, ‖(G.adjMatrix ℕ v w : ℂ) * x w‖ := norm_sum_le _ _
        _ = _ := by simp only [norm_mul, Complex.norm_natCast]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (fun w => (G.adjMatrix ℕ v w : ℝ)) (fun w => (G.adjMatrix ℕ v w : ℝ) * ‖x w‖)
    simp only [mul_pow, adjacency_sq] at hcs
    have he (w : V) : (G.adjMatrix ℕ v w : ℝ) * ((G.adjMatrix ℕ v w : ℝ) * ‖x w‖) =
        (G.adjMatrix ℕ v w : ℝ) * ‖x w‖ := by
      rw [← mul_assoc, ← pow_two, adjacency_sq]
    simp only [he, adjacency_cast_row G hG] at hcs
    exact (sq_le_sq₀ (norm_nonneg _) (sum_nonneg fun _ _ => by positivity)).mpr htri |>.trans hcs
  calc
    _ ≤ ∑ v, (k : ℝ) * ∑ w, (G.adjMatrix ℕ v w : ℝ) * ‖x w‖ ^ 2 :=
      sum_le_sum fun v _ => hrow v
    _ = _ := by
      simp only [← mul_sum]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, adjacency_cast_col G hG]
      rw [← mul_sum, pow_two, mul_assoc]

private lemma regular_energy {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] {k : ℕ} (hG : G.IsRegularOfDegree k)
    (x y : EuclideanSpace ℂ V) :
    (∑ v, ∑ w, (G.adjMatrix ℕ v w : ℝ) * ‖x w - y v‖ ^ 2) =
      (k : ℝ) * ‖x‖ ^ 2 + (k : ℝ) * ‖y‖ ^ 2 -
        2 * (inner ℂ y (G.adjOperator x)).re := by
  simp only [norm_sub_sq (𝕜 := ℂ), mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have hx : (∑ v, ∑ w, (G.adjMatrix ℕ v w : ℝ) * ‖x w‖ ^ 2) = (k : ℝ) * ‖x‖ ^ 2 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, adjacency_cast_col G hG, ← mul_sum,
      EuclideanSpace.norm_sq_eq]
  have hy : (∑ v, ∑ w, (G.adjMatrix ℕ v w : ℝ) * ‖y v‖ ^ 2) = (k : ℝ) * ‖y‖ ^ 2 := by
    simp only [← Finset.sum_mul, adjacency_cast_row G hG, ← mul_sum,
      EuclideanSpace.norm_sq_eq]
  rw [hx, hy]
  have hin : inner ℂ y (G.adjOperator x) = ∑ v, ∑ w,
      (G.adjMatrix ℕ v w : ℂ) * inner ℂ (y v) (x w) := by
    rw [PiLp.inner_apply]
    simp only [adjOperator_apply, ← natCast_adjMatrix_apply (α := ℂ), ← smul_eq_mul,
      inner_sum, inner_smul_right]
  have hc : (∑ v, ∑ w, (G.adjMatrix ℕ v w : ℝ) * (inner ℂ (y v) (x w)).re) =
      (inner ℂ y (G.adjOperator x)).re := by
    rw [hin]
    simp only [Complex.re_sum, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero]
  have hm : (∑ v, ∑ w, (G.adjMatrix ℕ v w : ℝ) *
      (2 * RCLike.re (inner ℂ (x w) (y v)))) =
      2 * (inner ℂ y (G.adjOperator x)).re := by
    simp only [mul_left_comm _ (2 : ℝ), ← mul_sum]
    congr 1
    rw [← hc]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro w _
    rw [inner_re_symm]
    rfl
  rw [hm]
  ring

/-- Along an arc of a regular digraph of positive degree, the target coordinate of a
peripheral eigenvector is the source coordinate times the eigenvalue divided by the degree. -/
theorem eigenvector_apply_of_adj {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k)
    (hG : G.IsRegularOfDegree k) {z : ℂ} (hz : ‖z‖ = (k : ℝ))
    {x : EuclideanSpace ℂ V} (hx : G.adjOperator x = z • x) {v w : V}
    (hvw : G.Adj v w) : x w = (z / (k : ℂ)) * x v := by
  let y : EuclideanSpace ℂ V := (z / (k : ℂ)) • x
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hnorm : ‖z / (k : ℂ)‖ = 1 := by
    rw [norm_div, hz, Complex.norm_natCast, div_self hkR.ne']
  have hxy : G.adjOperator x = (k : ℂ) • y := by
    rw [hx]
    dsimp [y]
    rw [smul_smul, mul_div_cancel₀ _ (by exact_mod_cast hk.ne')]
  have hs : (∑ v, ∑ w, (G.adjMatrix ℕ v w : ℝ) * ‖x w - y v‖ ^ 2) = 0 := by
    rw [regular_energy G hG, hxy, inner_smul_right, inner_self_eq_norm_sq_to_K]
    change (k : ℝ) * ‖x‖ ^ 2 + (k : ℝ) * ‖y‖ ^ 2 -
      2 * ((k : ℂ) * ((‖y‖ : ℂ) ^ 2)).re = 0
    rw [← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.natCast_re, Complex.ofReal_re,
      Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero]
    have hyn : ‖y‖ = ‖x‖ := by simp only [y, norm_smul, hnorm, one_mul]
    rw [hyn]
    ring
  have he : (G.adjMatrix ℕ v w : ℝ) * ‖x w - y v‖ ^ 2 ≤ 0 := by
    rw [← hs]
    calc
      _ ≤ ∑ u, (G.adjMatrix ℕ v u : ℝ) * ‖x u - y v‖ ^ 2 :=
        Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ w)
      _ ≤ _ := Finset.single_le_sum
        (f := fun u => ∑ w, (G.adjMatrix ℕ u w : ℝ) * ‖x w - y u‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ v)
  simp only [adjMatrix_apply, hvw, ite_true, Nat.cast_one, one_mul] at he
  have : x w = y v := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x w - y v)]))
  exact this

/-- A peripheral eigenvector of the adjacency operator of a positive-degree regular digraph
is also an eigenvector of its adjoint, with the conjugate eigenvalue. -/
theorem adjoint_apply_of_peripheral_eigenvector {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k)
    (hG : G.IsRegularOfDegree k) {z : ℂ} (hz : ‖z‖ = (k : ℝ))
    {x : EuclideanSpace ℂ V} (hx : G.adjOperator x = z • x) :
    G.adjOperator.adjoint x = (starRingEnd ℂ z) • x := by
  classical
  let A := G.adjMatrix ℂ
  have hstar : G.adjOperator.adjoint = Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) Aᴴ := by
    exact (map_star (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ)) A).symm
  have hzz (w v : V) (h : G.Adj w v) :
      (k : ℂ) * x w = (starRingEnd ℂ z) * x v := by
    have he := eigenvector_apply_of_adj G hk hG hz hx h
    have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have hnorm : (starRingEnd ℂ z) * z = (k : ℂ) * (k : ℂ) := by
      rw [Complex.conj_mul']
      rw [hz]
      push_cast
      ring
    rw [he, ← mul_assoc, ← mul_div_assoc, hnorm, mul_div_cancel_right₀ _ hk0]
  rw [hstar]
  apply PiLp.ext
  intro v
  change (∑ w, (Aᴴ v w) * x w) = (starRingEnd ℂ z) * x v
  have he : ∀ w, Aᴴ v w * x w = (G.adjMatrix ℕ w v : ℂ) *
      ((starRingEnd ℂ z) / (k : ℂ) * x v) := by
    intro w
    by_cases h : G.Adj w v
    · have hh := hzz w v h
      have hh' : x w = (starRingEnd ℂ z) / (k : ℂ) * x v := by
        apply (mul_left_cancel₀ (show (k : ℂ) ≠ 0 by exact_mod_cast hk.ne'))
        rw [← mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast hk.ne')]
        exact hh
      simp [A, Matrix.conjTranspose_apply, h, hh']
    · simp [A, Matrix.conjTranspose_apply, h]
  simp_rw [he]
  rw [← sum_mul, ← Nat.cast_sum, hG.2 v, ← mul_assoc,
    mul_div_cancel₀ _ (by exact_mod_cast hk.ne')]

/-- On a weakly connected regular digraph of positive degree, a peripheral eigenvector
that vanishes at one vertex is zero. -/
theorem eq_zero_of_peripheral_eigenvector_apply_eq_zero {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k)
    (hG : G.IsRegularOfDegree k) (hconn : G.toSimpleGraphInclusive.Connected) {z : ℂ} (hz : ‖z‖ = (k : ℝ))
    {x : EuclideanSpace ℂ V} (hx : G.adjOperator x = z • x) {v : V} (hv : x v = 0) :
    x = 0 := by
  have hz0 : z / (k : ℂ) ≠ 0 := by
    apply div_ne_zero
    · intro h
      rw [h, norm_zero] at hz
      exact (Nat.cast_ne_zero.mpr hk.ne') hz.symm
    · exact_mod_cast hk.ne'
  have hall : ∀ w, x w = 0 := by
    intro w
    have hp := (SimpleGraph.reachable_iff_reflTransGen v w).mp (hconn v w)
    induction hp with
    | refl => exact hv
    | @tail b c _ hbc ih =>
      rcases hbc.2 with hbc | hcb
      · rw [eigenvector_apply_of_adj G hk hG hz hx hbc, ih, mul_zero]
      · have h := eigenvector_apply_of_adj G hk hG hz hx hcb
        rw [ih] at h
        exact (mul_eq_zero.mp h.symm).resolve_left hz0
  exact PiLp.ext hall

/-- On a weakly connected regular digraph of positive degree, every peripheral eigenspace
is spanned by any of its nonzero vectors. -/
theorem exists_smul_eq_of_peripheral_eigenvectors {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k)
    (hG : G.IsRegularOfDegree k) (hconn : G.toSimpleGraphInclusive.Connected) {z : ℂ} (hz : ‖z‖ = (k : ℝ))
    {x y : EuclideanSpace ℂ V} (hx : G.adjOperator x = z • x) (hy : G.adjOperator y = z • y)
    (hx0 : x ≠ 0) : ∃ c : ℂ, y = c • x := by
  let v : V := Classical.choice hconn.nonempty
  have hv : x v ≠ 0 := fun h => hx0 (eq_zero_of_peripheral_eigenvector_apply_eq_zero G hk hG hconn hz hx h)
  let c := y v / x v
  have he : G.adjOperator (y - c • x) = z • (y - c • x) := by
    simp only [map_sub, map_smul, hx, hy, smul_sub, smul_comm c z]
  have h0 : (y - c • x) v = 0 := by
    change y v - c * x v = 0
    rw [show c = y v / x v from rfl, div_mul_cancel₀ _ hv, sub_self]
  exact ⟨c, sub_eq_zero.mp (eq_zero_of_peripheral_eigenvector_apply_eq_zero G hk hG hconn hz he h0)⟩

private lemma edge_function_pow {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {q : ℂ} {x : EuclideanSpace ℂ V}
    (hx : ∀ v w, G.Adj v w → x w = q * x v)
    (l : ℕ) (v w : V) (hp : 0 < (G.adjMatrix ℕ ^ l) v w) :
    x w = q ^ l * x v := by
  induction l generalizing w with
  | zero =>
    have hvw : v = w := by
      by_contra h
      simp [Matrix.one_apply_ne h] at hp
    subst w
    simp
  | succ l ih =>
    rw [pow_succ, Matrix.mul_apply] at hp
    obtain ⟨u, _, hu⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hp
    have hu1 : 0 < (G.adjMatrix ℕ ^ l) v u := Nat.pos_of_mul_pos_right hu
    have hu2 : G.Adj u w := by
      have ha := Nat.pos_of_mul_pos_left hu
      by_contra h
      simp [h] at ha
    rw [hx u w hu2, ih u hu1, pow_succ]
    ring

/-- For a weakly connected `k`-regular digraph of positive degree and period `m`,
every peripheral eigenvalue `z` satisfies `z ^ m = k ^ m`. -/
theorem pow_eq_of_peripheral_eigenvector {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] {k m : ℕ} (hk : 0 < k)
    (hG : G.IsRegularOfDegree k) (hconn : G.toSimpleGraphInclusive.Connected) (hm : G.HasPeriod m)
    {z : ℂ} (hz : ‖z‖ = (k : ℝ)) {x : EuclideanSpace ℂ V}
    (hx : G.adjOperator x = z • x) (hx0 : x ≠ 0) : z ^ m = (k : ℂ) ^ m := by
  let q := z / (k : ℂ)
  have hqm : q ^ m = 1 := by
    classical
    apply orderOf_dvd_iff_pow_eq_one.mp
    apply ((hasPeriod_iff G m).mp hm (orderOf q)).mpr
    intro v l hp
    have hv : x v ≠ 0 := fun h => hx0 (eq_zero_of_peripheral_eigenvector_apply_eq_zero G hk hG hconn hz hx h)
    have h := edge_function_pow G (fun v w h => eigenvector_apply_of_adj G hk hG hz hx h) l v v hp
    have hq : q ^ l = 1 := by
      apply mul_right_cancel₀ hv
      simpa only [one_mul] using h.symm
    exact orderOf_dvd_iff_pow_eq_one.mpr hq
  rw [show q = z / (k : ℂ) from rfl, div_pow,
    div_eq_one_iff_eq (pow_ne_zero _ (by exact_mod_cast hk.ne'))] at hqm
  exact hqm

/-- A vector lies in the nontrivial space exactly when it is orthogonal to every
eigenvector whose eigenvalue has absolute value `k`. -/
theorem mem_nontrivialSpace_iff {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] (k : ℕ) (x : EuclideanSpace ℂ V) :
    x ∈ G.nontrivialSpace k ↔ ∀ z : ℂ, ‖z‖ = (k : ℝ) →
      ∀ y : EuclideanSpace ℂ V, G.adjOperator y = z • y → inner ℂ y x = 0 := by
  unfold nontrivialSpace
  rw [← Submodule.iInf_orthogonal]
  simp only [Submodule.mem_iInf]
  apply forall_congr'
  intro z
  by_cases h : ‖z‖ = (k : ℝ)
  · simp only [h, iSup_pos, forall_true_left, Submodule.mem_orthogonal,
      Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe]
  · simp only [h, iSup_of_empty, Submodule.bot_orthogonal_eq_top, Submodule.mem_top,
      IsEmpty.forall_iff]

/-- The nontrivial space of a regular digraph of positive degree is invariant
under the adjacency operator. -/
theorem adjOperator_mem_nontrivialSpace {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k)
    (hG : G.IsRegularOfDegree k) {x : EuclideanSpace ℂ V} (hx : x ∈ G.nontrivialSpace k) :
    G.adjOperator x ∈ G.nontrivialSpace k := by
  rw [mem_nontrivialSpace_iff] at hx ⊢
  intro z hz y hy
  rw [← G.adjOperator.adjoint_inner_left, adjoint_apply_of_peripheral_eigenvector G hk hG hz hy, inner_smul_left,
    hx z hz y hy, mul_zero]

/-- On the nontrivial space of a regular digraph of positive degree, the compression
agrees with the adjacency operator. -/
theorem coe_nontrivialOperator_apply {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k)
    (hG : G.IsRegularOfDegree k) (x : G.nontrivialSpace k) :
    (G.nontrivialOperator k x : EuclideanSpace ℂ V) = G.adjOperator x := by
  change (G.nontrivialSpace k).starProjection (G.adjOperator x) = G.adjOperator x
  exact Submodule.starProjection_eq_self_iff.mpr (adjOperator_mem_nontrivialSpace G hk hG x.property)

/-- An eigenvector with eigenvalue of absolute value different from `k` lies in
the nontrivial space of a `k`-regular digraph of positive degree. -/
theorem mem_nontrivialSpace_of_eigenvector {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k)
    (hG : G.IsRegularOfDegree k) {z : ℂ} (hz : ‖z‖ ≠ (k : ℝ)) {x : EuclideanSpace ℂ V}
    (hx : G.adjOperator x = z • x) : x ∈ G.nontrivialSpace k := by
  rw [mem_nontrivialSpace_iff]
  intro w hw y hy
  have h := G.adjOperator.adjoint_inner_left x y
  rw [adjoint_apply_of_peripheral_eigenvector G hk hG hw hy, inner_smul_left, starRingEnd_self_apply,
    hx, inner_smul_right] at h
  have hzw : w ≠ z := fun e => hz (e ▸ hw)
  exact (mul_eq_mul_right_iff.mp h).resolve_left hzw

private lemma eigenvector_spectrum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (T : E →L[ℂ] E) {z : ℂ} {x : E}
    (hx0 : x ≠ 0) (hx : T x = z • x) : z ∈ spectrum ℂ T := by
  have hs : z ∈ spectrum ℂ T.toLinearMap :=
    Module.End.hasEigenvalue_iff_mem_spectrum.mp
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hx, hx0⟩)
  rw [← AlgEquiv.spectrum_eq (Module.End.toContinuousLinearMap (𝕜 := ℂ) E)] at hs
  exact hs

private lemma eigenvector_radius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] (T : E →L[ℂ] E) {z : ℂ} {x : E}
    (hx0 : x ≠ 0) (hx : T x = z • x) : ‖z‖ ≤ (spectralRadius ℂ T).toReal := by
  have hz := eigenvector_spectrum T hx0 hx
  have hl : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ T := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup_of_le z (le_iSup_of_le hz le_rfl)
  have ht : spectralRadius ℂ T ≠ ⊤ :=
    ne_of_lt ((spectralRadius_le_nnNorm (𝕜 := ℂ) T).trans_lt ENNReal.coe_lt_top)
  exact ENNReal.toReal_mono ht hl

/-- The nontrivial spectral radius bounds the norm of each nontrivial eigenvalue
of a regular digraph of positive degree. -/
theorem norm_eigenvalue_le_nontrivialSpectralRadius {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k)
    (hG : G.IsRegularOfDegree k) {z : ℂ} (hz : ‖z‖ ≠ (k : ℝ)) {x : EuclideanSpace ℂ V}
    (hx0 : x ≠ 0) (hx : G.adjOperator x = z • x) : ‖z‖ ≤ G.nontrivialSpectralRadius k := by
  let v : G.nontrivialSpace k := ⟨x, mem_nontrivialSpace_of_eigenvector G hk hG hz hx⟩
  apply eigenvector_radius (G.nontrivialOperator k) (x := v)
  · intro h
    exact hx0 (congrArg Subtype.val h)
  · apply Subtype.ext
    rw [coe_nontrivialOperator_apply G hk hG]
    exact hx

/-- Each row of the `p`th power of the adjacency matrix of a `k`-regular
digraph sums to `k ^ p`. -/
theorem IsRegularOfDegree.sum_adjMatrix_pow_row {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj]
    {k : ℕ} (hG : G.IsRegularOfDegree k) (p : ℕ) (v : V) : ∑ w, (G.adjMatrix ℕ ^ p) v w = k ^ p := by
  induction p with
  | zero => simp [Matrix.one_apply]
  | succ p ih =>
    simp only [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← mul_sum, hG.1, ← sum_mul, ih]

/-- The entries of an adjacency matrix power are the coordinates of the corresponding
adjacency operator power on the standard basis. -/
theorem adjOperator_pow_basisFun_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (p : ℕ) (v w : V) :
    ((G.adjOperator ^ p) (EuclideanSpace.basisFun V ℂ w)) v =
      ((G.adjMatrix ℕ ^ p) v w : ℂ) := by
  have hc : G.adjOperator ^ p = Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ)
      ((G.adjMatrix ℕ ^ p).map (Nat.cast : ℕ → ℂ)) := by
    have hmat : (G.adjMatrix ℕ).map (Nat.castRingHom ℂ) = G.adjMatrix ℂ := by
      ext v w
      exact natCast_adjMatrix_apply G v w
    change G.adjOperator ^ p = Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ)
      ((G.adjMatrix ℕ ^ p).map (Nat.castRingHom ℂ))
    rw [Matrix.map_pow, hmat, map_pow]
    rfl
  rw [hc, EuclideanSpace.basisFun_apply]
  change ((G.adjMatrix ℕ ^ p).map (Nat.cast : ℕ → ℂ) *ᵥ (Pi.single w 1)) v = _
  simp [Matrix.mulVec_single]

end Digraph
