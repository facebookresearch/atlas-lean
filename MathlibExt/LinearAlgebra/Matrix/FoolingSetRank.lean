/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Topology.Algebra.Ring.Real

open Filter Polynomial
open scoped Topology

/-!
# Fooling-set matrices with asymptotically optimal rank

For every prime `p`, this file constructs an unbounded family of fooling-set matrices over
`ZMod p` whose size divided by the square of the rank tends to one.

The proofs are copied from this repository's formalization of Friesen and Theis's paper
*Fooling-Sets and Rank in Nonzero Characteristic* (arXiv:1305.2468v1, Theorem 3.1),
`FormalizedPapers/LinearAlgebra/FriesenTheis2013/FoolingSetsAndRank.lean`.
The original Lean producer is unverified.
-/

namespace Matrix

noncomputable section

private def recurrencePolynomial (K : Type*) [Semiring K] (r : ℕ) : K[X] :=
  X ^ r + (X + 1)

private lemma recurrencePolynomial_degree (K : Type*) [Field K] {r : ℕ} (hr : 1 < r) :
    (recurrencePolynomial K r).degree = r := by
  have hlow : (X + 1 : K[X]).degree < (X ^ r : K[X]).degree := by
    rw [← Polynomial.C_1, degree_X_add_C, degree_X_pow]
    exact WithBot.coe_lt_coe.mpr hr
  exact (degree_add_eq_left_of_degree_lt hlow).trans (degree_X_pow r)

private lemma recurrencePolynomial_natDegree (K : Type*) [Field K] {r : ℕ} (hr : 1 < r) :
    (recurrencePolynomial K r).natDegree = r :=
  natDegree_eq_of_degree_eq_some (recurrencePolynomial_degree K hr)

private lemma recurrencePolynomial_monic (K : Type*) [Field K] {r : ℕ} (hr : 1 < r) :
    (recurrencePolynomial K r).Monic := by
  apply monic_X_pow_add
  rw [← Polynomial.C_1, degree_X_add_C]
  exact WithBot.coe_lt_coe.mpr hr

private def initialFunctional (K : Type*) [Field K] {r : ℕ} (hr : 1 < r) :
    AdjoinRoot (recurrencePolynomial K r) →ₗ[K] K :=
  (Polynomial.lcoeff K 0).comp
    (AdjoinRoot.modByMonicHom (recurrencePolynomial_monic K hr))

private lemma initialFunctional_pow (K : Type*) [Field K] {r : ℕ} (hr : 1 < r)
    {k : ℕ} (hk : k < r) :
    initialFunctional K hr (AdjoinRoot.root (recurrencePolynomial K r) ^ k) =
      if k = 0 then 1 else 0 := by
  have hdeg : (X ^ k : K[X]).degree < (recurrencePolynomial K r).degree := by
    rw [degree_X_pow, recurrencePolynomial_degree K hr]
    exact WithBot.coe_lt_coe.mpr hk
  change ((AdjoinRoot.modByMonicHom (recurrencePolynomial_monic K hr))
    (AdjoinRoot.root (recurrencePolynomial K r) ^ k)).coeff 0 = _
  rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff (recurrencePolynomial_monic K hr)).mpr hdeg]
  simp only [coeff_X_pow, eq_comm]

private lemma root_recurrence (K : Type*) [Field K] (r : ℕ) :
    AdjoinRoot.root (recurrencePolynomial K r) ^ r =
      -AdjoinRoot.root (recurrencePolynomial K r) - 1 := by
  have h := AdjoinRoot.mk_self (f := recurrencePolynomial K r)
  change AdjoinRoot.mk (recurrencePolynomial K r) (X ^ r + (X + 1)) = 0 at h
  rw [map_add, map_add, map_pow, AdjoinRoot.mk_X, map_one] at h
  linear_combination h

private lemma root_period {S : Type*} [CommRing S] (p t : ℕ) [Fact p.Prime] [CharP S p]
    (x : S) (hx : x ^ (p ^ t + 1) = -x - 1) :
    x ^ ((p ^ t + 1) * p ^ t + 1) = 1 := by
  have hneg : (-x - 1) ^ p ^ t = -x ^ p ^ t - 1 := by
    rw [sub_eq_add_neg, ← neg_add, ← neg_one_mul (x + 1), mul_pow,
      neg_one_pow_char_pow, add_pow_char_pow, one_pow]
    ring
  have hpow : x ^ ((p ^ t + 1) * p ^ t) = -x ^ p ^ t - 1 := by
    rw [pow_mul, hx, hneg]
  rw [pow_succ, hpow]
  have hmul : x ^ p ^ t * x = -x - 1 := by simpa only [pow_succ] using hx
  linear_combination -hmul

private lemma functional_recurrence {K S : Type*} [Field K] [CommRing S] [Algebra K S]
    (L : S →ₗ[K] K) (x : S) (r : ℕ) (hx : x ^ r = -x - 1) (k : ℕ) :
    L (x ^ (k + r)) = -L (x ^ k) - L (x ^ (k + 1)) := by
  have he : x ^ (k + r) = -x ^ k - x ^ (k + 1) := by
    rw [pow_add, hx, pow_succ]
    ring
  rw [he, map_sub, map_neg]

private lemma zero_blocks {K : Type*} [Ring K] {r : ℕ} (f : ℕ → K)
    (hi : ∀ k, 0 < k → k < r → f k = 0)
    (hf : ∀ k, f (k + r) = -f k - f (k + 1)) :
    ∀ j i, 0 < i → i + j < r → f (j * r + i) = 0 := by
  intro j
  induction j with
  | zero =>
      intro i hi' hij
      simpa only [zero_mul, zero_add] using hi i hi' (by omega)
  | succ j ih =>
      intro i hi' hij
      rw [show (j + 1) * r + i = (j * r + i) + r by ring, hf,
        ih i hi' (by omega), show j * r + i + 1 = j * r + (i + 1) by omega,
        ih (i + 1) (by omega) (by omega)]
      simp

private lemma complementary_zeros {K : Type*} [MulZeroClass K] {r : ℕ} (hr : 1 < r)
    (f : ℕ → K) (hz : ∀ j i, 0 < i → i + j < r → f (j * r + i) = 0)
    {k : ℕ} (hk : 0 < k) (hkn : k < r * (r - 1) + 1) :
    f k * f (r * (r - 1) + 1 - k) = 0 := by
  let j := k / r
  let i := k % r
  have hr0 : 0 < r := by omega
  have hi : i < r := Nat.mod_lt _ hr0
  have he : k = j * r + i := by
    dsimp [j, i]
    simpa only [Nat.mul_comm] using (Nat.div_add_mod k r).symm
  have hj : j < r := by
    dsimp [j]
    apply (Nat.div_lt_iff_lt_mul hr0).mpr
    have hrsub : r - 1 + 1 = r := by omega
    nlinarith
  by_cases hi0 : i = 0
  · have hj0 : 0 < j := by
      by_contra h
      have : j = 0 := Nat.eq_zero_of_not_pos h
      simp [this, hi0] at he
      omega
    have hsub : r - 1 - j + j = r - 1 := by omega
    have he' : r * (r - 1) + 1 - k = (r - 1 - j) * r + 1 := by
      have : k + ((r - 1 - j) * r + 1) = r * (r - 1) + 1 := by
        rw [he, hi0]
        nlinarith [congrArg (fun a : ℕ => a * r) hsub]
      omega
    rw [he', hz (r - 1 - j) 1 (by omega) (by omega), mul_zero]
  by_cases hij : i + j < r
  · rw [he, hz j i (by omega) hij, zero_mul]
  · have hj' : j < r - 1 := by
      by_contra h
      have hje : j = r - 1 := by omega
      rw [hje] at he
      nlinarith
    have hsub : r - 1 - (j + 1) + (j + 1) = r - 1 := by omega
    have hisub : r + 1 - i + i = r + 1 := by omega
    have he' : r * (r - 1) + 1 - k =
        (r - 1 - (j + 1)) * r + (r + 1 - i) := by
      have : k + ((r - 1 - (j + 1)) * r + (r + 1 - i)) =
          r * (r - 1) + 1 := by
        rw [he]
        nlinarith [congrArg (fun a : ℕ => a * r) hsub]
      omega
    rw [he', hz (r - 1 - (j + 1)) (r + 1 - i) (by omega) (by omega), mul_zero]

private lemma periodic_power {S : Type*} [Monoid S] {n : ℕ} {x : S} (hx : x ^ n = 1)
    (k : ℕ) : x ^ (n + k) = x ^ k := by
  rw [pow_add, hx, one_mul]

private lemma bilinear_matrix_rank_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {m n : ℕ} (a : Fin m → V →ₗ[K] K) (b : Fin n → V) :
    (Matrix.of (fun i j => a i (b j))).rank ≤ Module.finrank K V := by
  let A : V →ₗ[K] (Fin m → K) := LinearMap.pi a
  have hle : Submodule.span K (Set.range (Matrix.of (fun i j => a i (b j))).col) ≤
      LinearMap.range A := by
    apply Submodule.span_le.mpr
    rintro v ⟨j, rfl⟩
    exact ⟨b j, rfl⟩
  rw [Matrix.rank_eq_finrank_span_cols]
  exact (Submodule.finrank_mono hle).trans A.finrank_range_le

private def cyclicMatrix {K S : Type*} [Field K] [CommRing S] [Algebra K S]
    (L : S →ₗ[K] K) (x : S) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of (fun i j => L (x ^ (i.val + (n - j.val))))

private lemma cyclicMatrix_diag {K S : Type*} [Field K] [CommRing S] [Algebra K S]
    (L : S →ₗ[K] K) (x : S) {n : ℕ} (hx : x ^ n = 1) (i : Fin n) :
    cyclicMatrix L x n i i = L 1 := by
  change L (x ^ (i.val + (n - i.val))) = L 1
  rw [Nat.add_sub_of_le i.isLt.le, hx]

private lemma cyclicMatrix_below {K S : Type*} [Field K] [CommRing S] [Algebra K S]
    (L : S →ₗ[K] K) (x : S) {n : ℕ} (hx : x ^ n = 1)
    (i j : Fin n) (hji : j.val ≤ i.val) :
    cyclicMatrix L x n i j = L (x ^ (i.val - j.val)) := by
  change L (x ^ (i.val + (n - j.val))) = _
  rw [show i.val + (n - j.val) = n + (i.val - j.val) by omega,
    periodic_power hx]

private lemma cyclicMatrix_above {K S : Type*} [Field K] [CommRing S] [Algebra K S]
    (L : S →ₗ[K] K) (x : S) {n : ℕ} (i j : Fin n) (hij : i.val ≤ j.val) :
    cyclicMatrix L x n i j = L (x ^ (n - (j.val - i.val))) := by
  change L (x ^ (i.val + (n - j.val))) = _
  congr 2
  omega

private lemma cyclicMatrix_fooling {K S : Type*} [Field K] [CommRing S] [Algebra K S]
    (L : S →ₗ[K] K) (x : S) {r : ℕ} (hr : 1 < r)
    (hx : x ^ (r * (r - 1) + 1) = 1)
    (hzero : ∀ j i, 0 < i → i + j < r → L (x ^ (j * r + i)) = 0)
    (i j : Fin (r * (r - 1) + 1)) (hij : i ≠ j) :
    cyclicMatrix L x _ i j * cyclicMatrix L x _ j i = 0 := by
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [cyclicMatrix_above L x i j hlt.le, cyclicMatrix_below L x hx j i hlt.le,
      mul_comm]
    exact complementary_zeros hr (fun k => L (x ^ k)) hzero (by omega) (by omega)
  · rw [cyclicMatrix_below L x hx i j hgt.le, cyclicMatrix_above L x j i hgt.le]
    exact complementary_zeros hr (fun k => L (x ^ k)) hzero (by omega) (by omega)

private lemma cyclicMatrix_rank_le {K S : Type*} [Field K] [CommRing S] [Algebra K S]
    [Module.Finite K S] (L : S →ₗ[K] K) (x : S) (n : ℕ) :
    (cyclicMatrix L x n).rank ≤ Module.finrank K S := by
  have he : cyclicMatrix L x n = Matrix.of (fun (i j : Fin n) =>
      (L.comp (LinearMap.mulLeft K (x ^ i.val))) (x ^ (n - j.val))) := by
    ext i j
    simp [cyclicMatrix, pow_add]
  rw [he]
  exact bilinear_matrix_rank_le _ _

private lemma cyclicMatrix_rank_ge {K S : Type*} [Field K] [CommRing S] [Algebra K S]
    (L : S →ₗ[K] K) (x : S) {n r : ℕ} (hrn : r ≤ n) (hx : x ^ n = 1)
    (hone : L 1 = 1) (hi : ∀ k, 0 < k → k < r → L (x ^ k) = 0) :
    r ≤ (cyclicMatrix L x n).rank := by
  let e : Fin r → Fin n := Fin.castLE hrn
  let A := (cyclicMatrix L x n).submatrix e e
  have htri : A.IsUpperTriangular := by
    intro i j hji
    change cyclicMatrix L x n (e i) (e j) = 0
    rw [cyclicMatrix_below L x hx (e i) (e j) (by exact hji.le)]
    exact hi (i.val - j.val) (by exact Nat.sub_pos_of_lt hji) (by omega)
  have hdiag : ∀ i, A i i = 1 := by
    intro i
    exact (cyclicMatrix_diag L x hx (e i)).trans hone
  have hdet : A.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    simp only [hdiag, Finset.prod_const_one, ne_eq, one_ne_zero, not_false_eq_true]
  have hrank : A.rank = r := by
    simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  rw [← hrank]
  exact Matrix.rank_submatrix_le _ e e

private lemma exists_matrix_prime_power (p t : ℕ) [Fact p.Prime] :
    ∃ M : Matrix (Fin ((p ^ t + 1) * p ^ t + 1))
        (Fin ((p ^ t + 1) * p ^ t + 1)) (ZMod p),
      (∀ i, M i i = 1) ∧ (∀ i j, i ≠ j → M i j * M j i = 0) ∧
        M.rank = p ^ t + 1 := by
  have hp : p.Prime := Fact.out
  let r := p ^ t + 1
  have hr : 1 < r := by
    have : 0 < p ^ t := pow_pos hp.pos t
    dsimp [r]
    omega
  let P := recurrencePolynomial (ZMod p) r
  let S := AdjoinRoot P
  have hmon : P.Monic := recurrencePolynomial_monic (ZMod p) hr
  have hdeg : P.degree = r := recurrencePolynomial_degree (ZMod p) hr
  let : CharP S p := charP_of_injective_ringHom
    (AdjoinRoot.of.injective_of_monic_of_degree_pos hmon (by
      rw [hdeg]
      exact WithBot.coe_lt_coe.mpr (show (0 : ℕ) < r from Nat.zero_lt_of_lt hr))) p
  let : Module.Finite (ZMod p) S := hmon.finite_adjoinRoot
  have hdim : Module.finrank (ZMod p) S = r := by
    rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasisAux' hmon), Fintype.card_fin]
    exact recurrencePolynomial_natDegree (ZMod p) hr
  let x : S := AdjoinRoot.root P
  let L : S →ₗ[ZMod p] ZMod p := initialFunctional (ZMod p) hr
  have hrec : x ^ r = -x - 1 := root_recurrence (ZMod p) r
  have hperiod : x ^ (r * (r - 1) + 1) = 1 := by
    simpa only [r, Nat.add_sub_cancel] using root_period p t x hrec
  have hone : L 1 = 1 := by
    simpa only [pow_zero, ite_true] using
      initialFunctional_pow (ZMod p) hr (k := 0) (by omega)
  have hini : ∀ k, 0 < k → k < r → L (x ^ k) = 0 := by
    intro k hk0 hkr
    simpa only [ite_eq_right (Nat.ne_of_gt hk0)] using initialFunctional_pow (ZMod p) hr hkr
  have hz : ∀ j i, 0 < i → i + j < r → L (x ^ (j * r + i)) = 0 :=
    zero_blocks (fun k => L (x ^ k)) hini (functional_recurrence L x r hrec)
  have hrn : r ≤ r * (r - 1) + 1 := by
    have : 1 ≤ r - 1 := by omega
    nlinarith
  have hn : (p ^ t + 1) * p ^ t + 1 = r * (r - 1) + 1 := by
    dsimp [r]
  rw [hn]
  refine ⟨cyclicMatrix L x (r * (r - 1) + 1), ?_, ?_, ?_⟩
  · intro i
    exact (cyclicMatrix_diag L x hperiod i).trans hone
  · exact cyclicMatrix_fooling L x hr hperiod hz
  · apply le_antisymm
    · exact (cyclicMatrix_rank_le L x _).trans_eq hdim
    · exact cyclicMatrix_rank_ge L x hrn hperiod hone hini

/--
For a prime `p` and natural exponent `t`, there is a fooling-set matrix over `ZMod p`
of size `(p ^ t + 1) * p ^ t + 1` and rank `p ^ t + 1`. Its diagonal entries are all `1`.
-/
public theorem exists_foolingSetMatrix_prime_power (p t : ℕ) (hp : p.Prime) :
    ∃ M : Matrix (Fin ((p ^ t + 1) * p ^ t + 1))
        (Fin ((p ^ t + 1) * p ^ t + 1)) (ZMod p),
      (∀ i, M i i = 1) ∧ (∀ i j, i ≠ j → M i j * M j i = 0) ∧
        M.rank = p ^ t + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  exact exists_matrix_prime_power p t

private lemma prime_power_size_tendsto (p : ℕ) (hp : p.Prime) :
    Tendsto (fun t : ℕ => (p ^ t + 1) * p ^ t + 1) atTop atTop := by
  apply tendsto_atTop_mono (f := fun t : ℕ => t) _ tendsto_id
  intro t
  have ht : t < p ^ t := Nat.lt_pow_self hp.one_lt
  nlinarith

private lemma prime_power_ratio_tendsto (p : ℕ) (hp : p.Prime) :
    Tendsto (fun t : ℕ => (((p ^ t + 1) * p ^ t + 1 : ℕ) : ℝ) /
      ((p ^ t + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 1) := by
  have hgrow : Tendsto (fun t : ℕ => p ^ t + 1) atTop atTop := by
    apply tendsto_atTop_mono (f := fun t : ℕ => t) _ tendsto_id
    intro t
    have ht : t < p ^ t := Nat.lt_pow_self hp.one_lt
    omega
  have hreal : Tendsto (fun t : ℕ => ((p ^ t + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hgrow
  have hinv : Tendsto (fun t : ℕ => ((p ^ t + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    hreal.inv_tendsto_atTop
  have heq (t : ℕ) : (((p ^ t + 1) * p ^ t + 1 : ℕ) : ℝ) /
        ((p ^ t + 1 : ℕ) : ℝ) ^ 2 =
      1 - ((p ^ t + 1 : ℕ) : ℝ)⁻¹ + (((p ^ t + 1 : ℕ) : ℝ)⁻¹) ^ 2 := by
    push_cast
    have hpos : 0 < (p : ℝ) ^ t + 1 :=
      add_pos_of_nonneg_of_pos (pow_nonneg (Nat.cast_nonneg p) t) zero_lt_one
    field_simp [ne_of_gt hpos]
    ring
  simp_rw [heq]
  convert (tendsto_const_nhds.sub hinv).add (hinv.pow 2) using 1
  norm_num

/--
For every prime `p`, there is an unbounded family of fooling-set matrices over
`ZMod p` for which the matrix size divided by the square of its rank tends to
`1`. The construction uses exponent `t + 1` for the natural index `t`.
-/
public theorem foolingSetMatrix_rank_ratio_tendsto (p : ℕ) (hp : p.Prime) :
    ∃ (n : ℕ → ℕ) (M : (t : ℕ) → Matrix (Fin (n t)) (Fin (n t)) (ZMod p)),
      (∀ t, (∀ i, M t i i ≠ 0) ∧
        (∀ i j, i ≠ j → M t i j * M t j i = 0)) ∧
      Tendsto n atTop atTop ∧
      Tendsto (fun t => (n t : ℝ) / ((M t).rank : ℝ) ^ 2) atTop (𝓝 1) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  choose M hdiag hoff hrank using
    (fun t : ℕ => exists_foolingSetMatrix_prime_power p (t + 1) hp)
  refine ⟨(fun t => (p ^ (t + 1) + 1) * p ^ (t + 1) + 1), M, ?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, hoff t⟩
    intro i
    rw [hdiag t i]
    exact one_ne_zero
  · exact (prime_power_size_tendsto p hp).comp (tendsto_add_atTop_nat 1)
  · simp_rw [hrank]
    exact (prime_power_ratio_tendsto p hp).comp (tendsto_add_atTop_nat 1)

end

end Matrix
