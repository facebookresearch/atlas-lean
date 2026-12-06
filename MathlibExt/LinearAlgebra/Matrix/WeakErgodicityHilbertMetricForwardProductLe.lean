/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Data.List.OfFn
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform geometric contraction of forward products

This module defines forward products, the Hilbert projective metric, and ergodic sets,
and proves uniform geometric contraction of forward products from an ergodic set.

Sources: A. López, *Problems in Stable Population Theory*, Office of Population Research,
Princeton (1961), chs. III–IV; J. E. Cohen, "Ergodicity of age structure in populations with
Markovian vital rates, II", Adv. Appl. Probab. 9 (1977) 18–37, p. 19; J. E. Cohen,
"Multiregional age-structured populations with changing rates: weak and stochastic ergodic
theorems", ch. 9 of K. C. Land and A. Rogers (eds.), *Multidimensional Mathematical
Demography*, Academic Press, New York (1982), pp. 477–503, §3, pp. 480–484; J. Hajnal, "On
products of non-negative matrices", Math. Proc. Cambridge Philos. Soc. 79 (1976) 521–530, for
ergodic sets; M. Golubitsky, E. B. Keeler and M. Rothschild, "Convergence of the age-structure:
applications of the projective metric", Theor. Popul. Biol. 7 (1975) 84–93, for the uniform
contraction.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.WeakErgodicityWanted

open Matrix

variable {n : ℕ}

/-- The forward product `A_{t-1} ⋯ A_1 A_0` of a sequence of projection matrices
(the identity for `t = 0`). -/
def forwardProduct (A : ℕ → Matrix (Fin n) (Fin n) ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | t + 1 => A t * forwardProduct A t

/-- The **Hilbert projective metric** `d(u, v) = ln (max_i u_i/v_i · max_i v_i/u_i)` between
positive vectors. -/
noncomputable def hilbertMetric (u v : Fin n → ℝ) : ℝ :=
  Real.log (⨆ i, u i / v i) + Real.log (⨆ i, v i / u i)

/-- **Ergodic set.** An ergodic set with parameters `q > 0` and `R > 0` (Hajnal 1976; Cohen 1982,
p. 481) is a set of nonnegative matrices such that every product of `q` matrices from the set is
strictly positive, and every matrix `M` in the set satisfies the entrywise ratio bound
`0 < M i j → R * M k l ≤ M i j` for all indices `i, j, k, l`. For `n > 0` this bound is
`min⁺(M) ≥ R · max(M)`: `primitive` with `q > 0` gives `M` a positive entry, since a nonnegative
`M` with none is `0` and the product of `q` copies of `0` is not positive. For `n = 0` the empty
matrix has no positive entry and every entrywise condition holds vacuously. -/
structure IsErgodicSet (X : Set (Matrix (Fin n) (Fin n) ℝ)) (q : ℕ) (R : ℝ) : Prop where
  pos_q : 0 < q
  pos_R : 0 < R
  nonneg : ∀ M ∈ X, ∀ i j, 0 ≤ M i j
  primitive : ∀ Ms : Fin q → Matrix (Fin n) (Fin n) ℝ, (∀ k, Ms k ∈ X) →
    ∀ i j, 0 < (List.ofFn Ms).prod i j
  ratio : ∀ M ∈ X, ∀ i j k l, 0 < M i j → R * M k l ≤ M i j

private lemma forwardProduct_eq_prod (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    forwardProduct A t = (List.ofFn fun i : Fin t => A i.rev).prod := by
  induction t with
  | zero => simp [forwardProduct]
  | succ t ih => simp [forwardProduct, List.ofFn_succ, ih]

private lemma forwardProduct_add (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (s t : ℕ) :
    forwardProduct A (s + t) = forwardProduct (fun k => A (s + k)) t *
      forwardProduct A s := by
  induction t with
  | zero => simp [forwardProduct]
  | succ t ih => simp [forwardProduct, ih, mul_assoc]

private lemma forwardProduct_nonneg {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    {q : ℕ} {R : ℝ} (hX : IsErgodicSet X q R)
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (hA : ∀ t, A t ∈ X) (t : ℕ) :
    ∀ i j, 0 ≤ forwardProduct A t i j := by
  induction t with
  | zero => intro i j; simp [forwardProduct, Matrix.one_apply]; split_ifs <;> norm_num
  | succ t ih =>
    intro i j
    rw [forwardProduct, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hX.nonneg _ (hA t) i k) (ih k j)

private lemma block_pos {X : Set (Matrix (Fin n) (Fin n) ℝ)} {q : ℕ} {R : ℝ}
    (hX : IsErgodicSet X q R) (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ t, A t ∈ X) : ∀ i j, 0 < forwardProduct A q i j := by
  rw [forwardProduct_eq_prod]
  exact hX.primitive _ (fun k => hA k.rev)

private lemma positive_mulVec {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i j, 0 < B i j) {u : Fin n → ℝ} (hu : 0 ≤ u) (hu0 : u ≠ 0) :
    ∀ i, 0 < (B *ᵥ u) i := by
  obtain ⟨j, hj⟩ := (Pi.lt_def.mp (lt_of_le_of_ne hu (Ne.symm hu0))).2
  intro i
  rw [Matrix.mulVec_apply_eq_sum]
  exact (mul_pos (hB i j) hj).trans_le
    (Finset.single_le_sum (fun k _ => mul_nonneg (hB i k).le (hu k)) (Finset.mem_univ j))

private lemma product_ratio {a b c : ℝ} (hb : 0 < b)
    (hcn : c * n ≤ a * b) {M N : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hN : ∀ i j, 0 ≤ N i j)
    (hrM : ∀ i j k l, 0 < M i j → a * M k l ≤ M i j)
    (hrN : ∀ i j k l, 0 < N i j → b * N k l ≤ N i j) :
    ∀ i j k l, 0 < (M * N) i j → c * (M * N) k l ≤ (M * N) i j := by
  intro i j k l hij
  rw [Matrix.mul_apply] at hij ⊢
  obtain ⟨s, _, hs⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun s _ => mul_nonneg (hM i s) (hN s j))).mp hij
  have hMs : 0 < M i s := (mul_pos_iff.mp hs).resolve_right (by
    intro h; linarith [hM i s]) |>.1
  have hNs : 0 < N s j := (mul_pos_iff.mp hs).resolve_right (by
    intro h; linarith [hM i s]) |>.2
  have hterm : ∀ r, a * b * (M k r * N r l) ≤ M i s * N s j := by
    intro r
    have h := mul_le_mul (hrM i s k r hMs) (hrN s j r l hNs)
      (mul_nonneg hb.le (hN r l)) (hM i s)
    nlinarith [h]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun r _ => hterm r)
  simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hn : 0 < (n : ℝ) := by
    have := s.is_lt
    exact_mod_cast (Nat.zero_lt_of_lt this)
  have hmn : 0 ≤ ∑ r, M k r * N r l :=
    Finset.sum_nonneg fun r _ => mul_nonneg (hM k r) (hN r l)
  have hbound : c * (∑ r, M k r * N r l) ≤ M i s * N s j := by
    nlinarith [mul_le_mul_of_nonneg_right hcn hmn]
  exact hbound.trans (Finset.single_le_sum
    (fun r _ => mul_nonneg (hM i r) (hN r j)) (Finset.mem_univ s))

private lemma forwardProduct_ratio {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    {q : ℕ} {R r : ℝ} (hX : IsErgodicSet X q R) (hr : 0 < r)
    (hrn : r * n ≤ R) (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ t, A t ∈ X) (t : ℕ) :
    ∀ i j k l, 0 < forwardProduct A t i j →
      r ^ t * forwardProduct A t k l ≤ forwardProduct A t i j := by
  induction t with
  | zero =>
    intro i j k l hij
    simp only [forwardProduct, pow_zero, one_mul, Matrix.one_apply] at hij ⊢
    split_ifs at hij ⊢ <;> norm_num at *
  | succ t ih =>
    rw [forwardProduct]
    apply product_ratio (pow_pos hr t) _ (hX.nonneg _ (hA t))
      (forwardProduct_nonneg hX A hA t) (hX.ratio _ (hA t)) ih
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hrn (pow_pos hr t).le]

private lemma row_pos {X : Set (Matrix (Fin n) (Fin n) ℝ)} {q : ℕ} {R : ℝ}
    (hX : IsErgodicSet X q R) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ X)
    (i : Fin n) : ∃ j, 0 < M i j := by
  obtain ⟨k, hq⟩ := Nat.exists_eq_succ_of_ne_zero hX.pos_q.ne'
  have h := block_pos hX (fun _ => M) (fun _ => hM) i i
  rw [hq, forwardProduct, Matrix.mul_apply] at h
  obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun j _ => mul_nonneg (hX.nonneg M hM i j)
      (forwardProduct_nonneg hX (fun _ => M) (fun _ => hM) k j i))).mp h
  refine ⟨j, ?_⟩
  exact ((mul_pos_iff.mp hj).resolve_right (by
    intro h; linarith [hX.nonneg M hM i j])).1

private lemma forwardProduct_preserves_pos {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    {q : ℕ} {R : ℝ} (hX : IsErgodicSet X q R)
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (hA : ∀ t, A t ∈ X)
    {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) (t : ℕ) :
    ∀ i, 0 < (forwardProduct A t *ᵥ v) i := by
  induction t with
  | zero => simpa [forwardProduct] using hv
  | succ t ih =>
    intro i
    obtain ⟨j, hj⟩ := row_pos hX (hA t) i
    rw [forwardProduct, ← Matrix.mulVec_mulVec, Matrix.mulVec_apply_eq_sum]
    exact (mul_pos hj (ih j)).trans_le
      (Finset.single_le_sum (fun k _ =>
        mul_nonneg (hX.nonneg _ (hA t) i k) (ih k).le) (Finset.mem_univ j))

private lemma interval_mulVec {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i j, 0 ≤ B i j) {u v : Fin n → ℝ} {m M : ℝ}
    (hlo : ∀ i, m * v i ≤ u i) (hhi : ∀ i, u i ≤ M * v i) :
    (∀ i, m * (B *ᵥ v) i ≤ (B *ᵥ u) i) ∧
      (∀ i, (B *ᵥ u) i ≤ M * (B *ᵥ v) i) := by
  constructor <;> intro i <;> simp only [Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
  · exact Finset.sum_le_sum fun j _ => by
      nlinarith [mul_le_mul_of_nonneg_left (hlo j) (hB i j)]
  · exact Finset.sum_le_sum fun j _ => by
      nlinarith [mul_le_mul_of_nonneg_left (hhi j) (hB i j)]

private lemma sum_pos_of_nonneg {u : Fin n → ℝ} (hu : 0 ≤ u) (hu0 : u ≠ 0) :
    0 < ∑ i, u i := by
  obtain ⟨i, hi⟩ := (Pi.lt_def.mp (lt_of_le_of_ne hu (Ne.symm hu0))).2
  exact Finset.sum_pos' (fun j _ => hu j) ⟨i, Finset.mem_univ i, hi⟩

private lemma block_initial_interval {B : Matrix (Fin n) (Fin n) ℝ}
    {c : ℝ} (hc : 0 < c)
    (hr : ∀ i j k l, c * B k l ≤ B i j) {u v : Fin n → ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hv0 : v ≠ 0) :
    let s := (∑ i, u i) / (∑ i, v i)
    (∀ i, (c * s) * (B *ᵥ v) i ≤ (B *ᵥ u) i) ∧
      (∀ i, (B *ᵥ u) i ≤ (s / c) * (B *ᵥ v) i) := by
  have hsv := sum_pos_of_nonneg hv hv0
  dsimp only
  constructor <;> intro i
  · have hinner : ∀ j, c * (B *ᵥ v) i ≤ B i j * (∑ k, v k) := by
      intro j
      simp only [Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => by
        nlinarith [mul_le_mul_of_nonneg_right (hr i j i k) (hv k)]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      mul_le_mul_of_nonneg_right (hinner j) (hu j))
    simp_rw [mul_right_comm (B i _) _ (u _)] at h
    simp only [← Finset.mul_sum, ← Finset.sum_mul, Matrix.mulVec_apply_eq_sum] at h
    apply (le_of_mul_le_mul_right ?_ hsv)
    calc
      c * ((∑ j, u j) / ∑ j, v j) * (B *ᵥ v) i * (∑ j, v j) =
          c * (B *ᵥ v) i * (∑ j, u j) := by field_simp
      _ ≤ _ := h
  · have hinner : ∀ j, c * (B *ᵥ u) i ≤ B i j * (∑ k, u k) := by
      intro j
      simp only [Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => by
        nlinarith [mul_le_mul_of_nonneg_right (hr i j i k) (hu k)]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      mul_le_mul_of_nonneg_right (hinner j) (hv j))
    simp_rw [mul_right_comm (B i _) _ (v _)] at h
    simp only [← Finset.mul_sum, ← Finset.sum_mul, Matrix.mulVec_apply_eq_sum] at h
    apply (le_of_mul_le_mul_left ?_ (mul_pos hc hsv))
    calc
      c * (∑ j, v j) * (B *ᵥ u) i ≤ (B *ᵥ v) i * (∑ j, u j) := by
        simp only [Matrix.mulVec_apply_eq_sum]
        nlinarith [h]
      _ = c * (∑ j, v j) * (((∑ j, u j) / ∑ j, v j) / c * (B *ᵥ v) i) := by
        field_simp

private lemma block_interval_contract {B : Matrix (Fin n) (Fin n) ℝ}
    {c : ℝ} (hc : 0 < c)
    (hr : ∀ i j k l, c * B k l ≤ B i j) {u v : Fin n → ℝ}
    (hv : 0 ≤ v) (hv0 : v ≠ 0) {m M : ℝ}
    (hlo : ∀ i, m * v i ≤ u i) (hhi : ∀ i, u i ≤ M * v i) :
    ∃ m' M', m ≤ m' ∧ M' ≤ M ∧
      (∀ i, m' * (B *ᵥ v) i ≤ (B *ᵥ u) i) ∧
      (∀ i, (B *ᵥ u) i ≤ M' * (B *ᵥ v) i) ∧
      M' - m' = (1 - c) * (M - m) := by
  have hsv := sum_pos_of_nonneg hv hv0
  let s := (∑ i, u i) / (∑ i, v i)
  have hsm : m ≤ s := by
    apply (le_div_iff₀ hsv).mpr
    simpa only [Finset.mul_sum] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlo i)
  have hsM : s ≤ M := by
    apply (div_le_iff₀ hsv).mpr
    simpa only [Finset.mul_sum] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hhi i)
  have hres : ∀ i j, 0 ≤ B i j - c * (B *ᵥ v) i / (∑ k, v k) := by
    intro i j
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hsv).mpr
    simp only [Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => by
      nlinarith [mul_le_mul_of_nonneg_right (hr i j i k) (hv k)]
  let N : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    B i j - c * (B *ᵥ v) i / (∑ k, v k)
  have hmap (w : Fin n → ℝ) (i : Fin n) :
      (N *ᵥ w) i = (B *ᵥ w) i - c * (B *ᵥ v) i / (∑ k, v k) * (∑ k, w k) := by
    rw [Matrix.mulVec_apply_eq_sum]
    dsimp only [N]
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Matrix.mulVec_apply_eq_sum]
  have hNv (i : Fin n) : (N *ᵥ v) i = (1 - c) * (B *ᵥ v) i := by
    rw [hmap, div_mul_cancel₀ _ hsv.ne']
    ring
  have hNu (i : Fin n) : (N *ᵥ u) i = (B *ᵥ u) i - c * s * (B *ᵥ v) i := by
    rw [hmap]
    dsimp [s]
    field_simp
  obtain ⟨hloN, hhiN⟩ := interval_mulVec hres hlo hhi
  refine ⟨c * s + (1 - c) * m, c * s + (1 - c) * M, ?_, ?_, ?_, ?_, by ring⟩
  · nlinarith
  · nlinarith
  · intro i
    have h := hloN i
    rw [hNv, hNu] at h
    nlinarith [h]
  · intro i
    have h := hhiN i
    rw [hNv, hNu] at h
    nlinarith [h]

private lemma metric_interval_le (hn : 0 < n) {u v : Fin n → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) {m M : ℝ} (hm : 0 < m)
    (hlo : ∀ i, m * v i ≤ u i) (hhi : ∀ i, u i ≤ M * v i) :
    hilbertMetric u v ≤ (M - m) / m := by
  let i : Fin n := ⟨0, hn⟩
  have hM : 0 < M := by nlinarith [hu i, hv i, hhi i]
  have huM : ∀ j, u j / v j ≤ M := fun j => (div_le_iff₀ (hv j)).mpr (hhi j)
  have hvm : ∀ j, v j / u j ≤ m⁻¹ := by
    intro j
    apply (div_le_iff₀ (hu j)).mpr
    apply (le_of_mul_le_mul_left ?_ hm)
    calc m * v j ≤ u j := hlo j
      _ = m * (m⁻¹ * u j) := by rw [← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]
  have hbu : BddAbove (Set.range fun j => u j / v j) := ⟨M, by rintro _ ⟨j, rfl⟩; exact huM j⟩
  have hbv : BddAbove (Set.range fun j => v j / u j) :=
    ⟨m⁻¹, by rintro _ ⟨j, rfl⟩; exact hvm j⟩
  have hsupU : 0 < ⨆ j, u j / v j := (div_pos (hu i) (hv i)).trans_le (le_ciSup hbu i)
  have hsupV : 0 < ⨆ j, v j / u j := (div_pos (hv i) (hu i)).trans_le (le_ciSup hbv i)
  have : Nonempty (Fin n) := ⟨i⟩
  calc
    hilbertMetric u v ≤ Real.log M + Real.log m⁻¹ :=
      add_le_add (Real.log_le_log hsupU (ciSup_le huM))
        (Real.log_le_log hsupV (ciSup_le hvm))
    _ = Real.log (M / m) := by rw [Real.log_div hM.ne' hm.ne', Real.log_inv]; ring
    _ ≤ M / m - 1 := Real.log_le_sub_one_of_pos (div_pos hM hm)
    _ = (M - m) / m := by field_simp

private lemma block_iterations (hn : 0 < n) {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    {q : ℕ} {R r : ℝ} (hX : IsErgodicSet X q R) (hr : 0 < r) (hrn : r * n ≤ R)
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (hA : ∀ t, A t ∈ X)
    {u v : Fin n → ℝ} (hv : ∀ i, 0 < v i) {m M : ℝ}
    (hlo : ∀ i, m * v i ≤ u i) (hhi : ∀ i, u i ≤ M * v i) (k : ℕ) :
    ∃ m' M', m ≤ m' ∧ M' ≤ M ∧
      (∀ i, m' * (forwardProduct A (q * k) *ᵥ v) i ≤
        (forwardProduct A (q * k) *ᵥ u) i) ∧
      (∀ i, (forwardProduct A (q * k) *ᵥ u) i ≤
        M' * (forwardProduct A (q * k) *ᵥ v) i) ∧
      M' - m' = (1 - r ^ q) ^ k * (M - m) := by
  induction k with
  | zero => exact ⟨m, M, le_rfl, le_rfl, by simpa [forwardProduct] using hlo,
      by simpa [forwardProduct] using hhi, by simp⟩
  | succ k ih =>
    obtain ⟨m', M', hmm, hMM, hl, hh, hw⟩ := ih
    let B := forwardProduct (fun t => A (q * k + t)) q
    have hB := block_pos hX (fun t => A (q * k + t)) (fun t => hA _)
    have hBr : ∀ i j s t, r ^ q * B s t ≤ B i j := fun i j s t =>
      forwardProduct_ratio hX hr hrn _ (fun t => hA _) q i j s t (hB i j)
    have hv' := forwardProduct_preserves_pos hX A hA hv (q * k)
    obtain ⟨m'', M'', hmmm, hMMM, hl', hh', hw'⟩ :=
      block_interval_contract (pow_pos hr q) hBr (fun i => (hv' i).le)
        (by intro h; have h' := hv' ⟨0, hn⟩; simp [h] at h') hl hh
    have hprod : forwardProduct A (q * (k + 1)) = B * forwardProduct A (q * k) := by
      rw [Nat.mul_add, Nat.mul_one, forwardProduct_add]
    refine ⟨m'', M'', hmm.trans hmmm, hMMM.trans hMM, ?_, ?_, ?_⟩
    · simpa only [hprod, ← Matrix.mulVec_mulVec] using hl'
    · simpa only [hprod, ← Matrix.mulVec_mulVec] using hh'
    · rw [hw', hw, pow_succ]
      ring

/-- **Uniform geometric contraction** (Cohen 1982, p. 482, after Golubitsky, Keeler and
Rothschild 1975). For an ergodic set `X` with parameters `(q, R)` there are constants `D > 0`
and `K ∈ (0, 1)` such that for every sequence of matrices from `X`, all nonzero nonnegative
initial vectors `u, v`, and all `t ≥ q`, the projected vectors are positive and their Hilbert
projective distance is at most `D K^t`.

Source: Cohen (1982), §3, p. 482. -/
public theorem hilbertMetric_forwardProduct_le (hn : 0 < n)
    {X : Set (Matrix (Fin n) (Fin n) ℝ)} {q : ℕ} {R : ℝ} (hX : IsErgodicSet X q R) :
    ∃ D K : ℝ, 0 < D ∧ 0 < K ∧ K < 1 ∧
      ∀ A : ℕ → Matrix (Fin n) (Fin n) ℝ, (∀ t, A t ∈ X) →
        ∀ u v : Fin n → ℝ, 0 ≤ u → u ≠ 0 → 0 ≤ v → v ≠ 0 → ∀ t, q ≤ t →
          (∀ i, 0 < (forwardProduct A t *ᵥ u) i) ∧ (∀ i, 0 < (forwardProduct A t *ᵥ v) i) ∧
          hilbertMetric (forwardProduct A t *ᵥ u) (forwardProduct A t *ᵥ v) ≤ D * K ^ t := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hX.pos_q
  let r : ℝ := min (R / ((n : ℝ) + 1)) (1 / 2)
  have hr : 0 < r := lt_min (div_pos hX.pos_R (by positivity)) (by norm_num)
  have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hrn : r * n ≤ R := by
    have h := (le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mp
      (min_le_left (R / ((n : ℝ) + 1)) (1 / 2))
    change r * ((n : ℝ) + 1) ≤ R at h
    nlinarith
  let c := r ^ q
  have hc : 0 < c := pow_pos hr q
  have hc1 : c < 1 := pow_lt_one₀ hr.le hr1 hX.pos_q.ne'
  let θ := 1 - c
  have hθ : 0 < θ := sub_pos.mpr hc1
  have hθ1 : θ < 1 := by dsimp [θ]; linarith
  let C := c⁻¹ * c⁻¹
  have hC : 0 < C := mul_pos (inv_pos.mpr hc) (inv_pos.mpr hc)
  let K := θ ^ (1 / (q : ℝ))
  let D := C * (θ⁻¹ * θ⁻¹)
  refine ⟨D, K, mul_pos hC (mul_pos (inv_pos.mpr hθ) (inv_pos.mpr hθ)),
    Real.rpow_pos_of_pos hθ _, Real.rpow_lt_one hθ.le hθ1 (by positivity), ?_⟩
  intro A hA u v hu hu0 hv hv0 t ht
  let U := forwardProduct A q *ᵥ u
  let V := forwardProduct A q *ᵥ v
  have hU : ∀ i, 0 < U i := positive_mulVec (block_pos hX A hA) hu hu0
  have hV : ∀ i, 0 < V i := positive_mulVec (block_pos hX A hA) hv hv0
  let s := (∑ i, u i) / (∑ i, v i)
  have hs : 0 < s := div_pos (sum_pos_of_nonneg hu hu0) (sum_pos_of_nonneg hv hv0)
  let m := c * s
  let M := s / c
  have hm : 0 < m := mul_pos hc hs
  have hwidth : M - m ≤ C * m := by
    have heq : C * m = s / c := by dsimp [C, m]; field_simp
    rw [heq]
    exact sub_le_self _ hm.le
  have hBr : ∀ i j k l, c * forwardProduct A q k l ≤ forwardProduct A q i j :=
    fun i j k l => forwardProduct_ratio hX hr hrn A hA q i j k l (block_pos hX A hA i j)
  obtain ⟨hlo, hhi⟩ := block_initial_interval hc hBr hu hv hv0
  let k := (t - q) / q
  let z := (t - q) % q
  let A' := fun j => A (q + j)
  have hA' : ∀ j, A' j ∈ X := fun j => hA _
  obtain ⟨m', M', hmm, _, hlo', hhi', hw⟩ :=
    block_iterations hn hX hr hrn A' hA' hV hlo hhi k
  have hm' : 0 < m' := hm.trans_le hmm
  let B := forwardProduct (fun j => A (q + q * k + j)) z
  have hsplit : t = q + (q * k + z) := by
    dsimp [k, z]
    have := Nat.mod_add_div (t - q) q
    omega
  have hprod : forwardProduct A t = B * forwardProduct A' (q * k) * forwardProduct A q := by
    rw [hsplit, forwardProduct_add, forwardProduct_add]
    simp only [A', B, Nat.add_assoc]
  have hVu : ∀ i, 0 < (forwardProduct A t *ᵥ v) i := by
    rw [hprod, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact forwardProduct_preserves_pos hX _ (fun j => hA _)
      (forwardProduct_preserves_pos hX A' hA' hV (q * k)) z
  have hUu : ∀ i, 0 < (forwardProduct A t *ᵥ u) i := by
    rw [hprod, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact forwardProduct_preserves_pos hX _ (fun j => hA _)
      (forwardProduct_preserves_pos hX A' hA' hU (q * k)) z
  obtain ⟨hlast, hlast'⟩ := interval_mulVec
    (forwardProduct_nonneg hX _ (fun j => hA _) z) hlo' hhi'
  have hlastU : ∀ i, m' * (forwardProduct A t *ᵥ v) i ≤ (forwardProduct A t *ᵥ u) i := by
    simpa only [hprod, ← Matrix.mulVec_mulVec] using hlast
  have hlastV : ∀ i, (forwardProduct A t *ᵥ u) i ≤ M' * (forwardProduct A t *ᵥ v) i := by
    simpa only [hprod, ← Matrix.mulVec_mulVec] using hlast'
  refine ⟨hUu, hVu, ?_⟩
  have hmetric := metric_interval_le hn hUu hVu hm' hlastU hlastV
  have hbound : (M' - m') / m' ≤ C * θ ^ k := by
    apply (div_le_iff₀ hm').mpr
    have h1 := mul_le_mul_of_nonneg_left hwidth (pow_pos hθ k).le
    have h2 := mul_le_mul_of_nonneg_left hmm (mul_pos hC (pow_pos hθ k)).le
    change M' - m' = θ ^ k * (M - m) at hw
    nlinarith [h1, h2]
  have hfl : (t : ℝ) / q - 2 ≤ (k : ℝ) := by
    have h := (Nat.sub_one_lt_floor (((t - q : ℕ) : ℝ) / q)).le
    rw [Nat.floor_div_eq_div] at h
    have hsub : ((t - q : ℕ) : ℝ) = (t : ℝ) - q := Nat.cast_sub ht
    rw [hsub] at h
    change (t : ℝ) / q - 2 ≤ ((t - q) / q : ℕ)
    have heq : ((t : ℝ) - q) / q - 1 = (t : ℝ) / q - 2 := by field_simp; ring
    linarith
  have hrate : θ ^ k ≤ (θ⁻¹ * θ⁻¹) * K ^ t := by
    have heq : (θ⁻¹ * θ⁻¹) * K ^ t = θ ^ ((t : ℝ) / q - 2) := by
      dsimp [K]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hθ.le]
      rw [← Real.rpow_neg_one, ← Real.rpow_add hθ, ← Real.rpow_add hθ]
      congr 1
      ring
    rw [heq, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hθ hθ1.le hfl
  calc
    hilbertMetric (forwardProduct A t *ᵥ u) (forwardProduct A t *ᵥ v) ≤ C * θ ^ k :=
      hmetric.trans hbound
    _ ≤ C * ((θ⁻¹ * θ⁻¹) * K ^ t) := mul_le_mul_of_nonneg_left hrate hC.le
    _ = D * K ^ t := by dsimp [D]; ring

end WantedExt.Biology.Ecology.WeakErgodicityWanted
