/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import Mathlib.Algebra.Field.ZMod

/-!
# Unique recovery from independent dense fountain packets

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003), §50.5, Exercise 50.11, p. 595 (not read; unverified), for the binary
dense-fountain model and its approximate $2^{-\Delta}$ failure probability.

Independent support: J. Fulman and L. Goldstein, [*Stein’s method and the rank distribution of random matrices over finite fields*](https://arxiv.org/pdf/1211.0504v4), arXiv:1211.0504v4 (14 May 2015), §1, Eq. (1), and proof of Theorem 1.1, reprint pp. 1 and 11.
For a uniform rectangular finite-field matrix with at least as many columns as rows and positive
row count, the paper gives the finite rank law and its full-row-rank product. Transposition
gives the full-column-rank probability. The paper's inequality (13), p. 6,
and the proof of the last claim of Lemma 2.3, pp. 7–8, give the two upper failure bounds. The
interpretation as packet recovery and the degenerate cases are proved here. -/

public section

namespace Cslib.CodingTheory.DenseFountain

open Matrix Finset Module
open scoped ENNReal

variable {F : Type*} [Field F] {k m : ℕ}

/-- **Unique source recovery from the received linear checks.**
Let $A$ be an $m$-by-$k$ check matrix over a field. For every source vector $x$, its packet
observations $Ax$ specify a unique source if and only if the $k$ columns of $A$ are linearly
independent. This criterion is independent of the transmitted symbols.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003), §50.5, Exercise 50.11, p. 595 (not read; unverified), for the binary
dense-fountain model and its approximate $2^{-\Delta}$ failure probability.

Independent support: J. Fulman and L. Goldstein, [*Stein’s method and the rank distribution of random matrices over finite fields*](https://arxiv.org/pdf/1211.0504v4), arXiv:1211.0504v4 (14 May 2015), §1, Eq. (1), and proof of Theorem 1.1, reprint pp. 1 and 11.
The paper counts matrices by rank. MacKay's Exercise 50.11, p. 595 (not read; unverified),
restates recovery from `K` received packets as full rank of a random `K × K` binary matrix,
the square binary case of this equivalence. -/
theorem unique_source_iff (A : Matrix (Fin m) (Fin k) F) (x : Fin k → F) :
    (∃! y, A *ᵥ y = A *ᵥ x) ↔ LinearIndependent F A.col := by
  rw [← Matrix.mulVec_injective_iff]
  constructor
  · intro h y z he
    have hshift : A *ᵥ (x + (y - z)) = A *ᵥ x := by simp [mulVec_add, mulVec_sub, he]
    have hx := h.unique hshift rfl
    exact sub_eq_zero.mp (by simpa using hx)
  · exact fun h ↦ ⟨x, rfl, fun y hy ↦ h hy⟩

/-- **Success probability of dense random fountain checks.**
For a finite field $F$, a source of $k$ symbols, and $m$ received packets, sample the entire
$m$-by-$k$ coefficient matrix uniformly. This assigns the same probability to each ordered
tuple of rows, i.e. each row is independent and uniform in $F^k$, including the zero row.
Success means that the observations uniquely determine the source; equivalently the matrix
acts injectively. No further law on erasures or source values is required.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003), §50.5, Exercise 50.11, p. 595 (not read; unverified), for the binary
dense-fountain model and its approximate $2^{-\Delta}$ failure probability.

Independent support: J. Fulman and L. Goldstein, [*Stein’s method and the rank distribution of random matrices over finite fields*](https://arxiv.org/pdf/1211.0504v4), arXiv:1211.0504v4 (14 May 2015), §1, Eq. (1), and proof of Theorem 1.1, reprint pp. 1 and 11.
The paper treats the uniform rectangular matrix model by its rank distribution. Its
interpretation as independent uniform packet coefficients, including the zero-source case, is
defined here. -/
noncomputable def success (F : Type*) [Field F] [Fintype F] (k m : ℕ) : ℝ :=
  ((PMF.uniformFintype (Matrix (Fin m) (Fin k) F)).toOuterMeasure
    {A | Function.Injective A.mulVec}).toReal

private lemma counts [Fintype F] (h : k ≤ m) :
    Nat.card {A : Matrix (Fin m) (Fin k) F // Function.Injective A.mulVec} =
      ∏ i : Fin k, (Fintype.card F ^ m - Fintype.card F ^ i.val) := by
  let e : {A : Matrix (Fin m) (Fin k) F // Function.Injective A.mulVec} ≃
      {c : Fin k → Fin m → F // LinearIndependent F c} := {
    toFun := fun A ↦ ⟨A.val.col, Matrix.mulVec_injective_iff.mp A.property⟩
    invFun := fun c ↦ ⟨Matrix.of (fun i j ↦ c.val j i), Matrix.mulVec_injective_iff.mpr c.property⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, card_linearIndependent, finrank_fin_fun]
  simpa only [finrank_fin_fun] using h

/-- **Exact rectangular full-rank probability.**
With $k$ source symbols and $m$ independent uniform check rows over a field of finite order $q$,
the probability of unique decoding is zero when $m<k$. Otherwise it is the product of
$1-q^i/q^m$ for $i=0,\ldots,k-1$. The empty product for $k=0$ is one. The atomic matrix law
factors as the product of the uniform row masses.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003), §50.5, Exercise 50.11, p. 595 (not read; unverified), for the binary
dense-fountain model and its approximate $2^{-\Delta}$ failure probability.

Independent support: J. Fulman and L. Goldstein, [*Stein’s method and the rank distribution of random matrices over finite fields*](https://arxiv.org/pdf/1211.0504v4), arXiv:1211.0504v4 (14 May 2015), §1, Eq. (1), and proof of Theorem 1.1, reprint pp. 1 and 11.
For positive row count and nonnegative excess columns, the finite zero-deficiency mass is a
product in the paper. Transposition gives the recovery probability at positive source count;
empty dimensions and the insufficient-packet case are handled here. -/
theorem success_eq (F : Type*) [Field F] [Fintype F] (k m : ℕ) :
    let q : ℝ := Fintype.card F
    (∀ A : Matrix (Fin m) (Fin k) F, PMF.uniformFintype _ A =
      ∏ j, PMF.uniformFintype (Fin k → F) (A j)) ∧
    success F k m = if k ≤ m then ∏ i : Fin k, (1 - q ^ i.val / q ^ m) else 0 := by
  classical
  intro q
  constructor
  · intro A
    rw [PMF.uniformFintype_apply]
    simp only [PMF.uniformFintype_apply, prod_const, card_univ, Fintype.card_fin]
    change (↑(Fintype.card (Fin m → Fin k → F)) : ℝ≥0∞)⁻¹ = _
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow]
  · let T := {A : Matrix (Fin m) (Fin k) F | Function.Injective A.mulVec}
    have hs : success F k m = (Nat.card T : ℝ) / q ^ (m * k) := by
      rw [success, PMF.toOuterMeasure_uniformFintype_apply, ENNReal.toReal_div]
      simp only [ENNReal.toReal_natCast]
      rw [← Nat.card_eq_fintype_card (α := T),
        ← Nat.card_eq_fintype_card (α := Matrix (Fin m) (Fin k) F), Matrix.card_matrix,
        Nat.card_fin, Nat.card_fin, Nat.card_eq_fintype_card (α := F), Nat.cast_pow, Nat.mul_comm]
    rw [hs]
    split_ifs with hk
    · have hcount : Nat.card T = _ := counts (F := F) hk
      rw [hcount, Nat.cast_prod]
      have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
      calc _ = (∏ i : Fin k, (q ^ m - q ^ i.val) / q ^ m) := by
             rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, ← pow_mul]
             congr 1
             apply prod_congr rfl; intro i _
             rw [Nat.cast_sub (Nat.pow_le_pow_right Fintype.card_pos (i.isLt.le.trans hk))]
             simp [q]
           _ = _ := by
             apply prod_congr rfl; intro i _
             rw [sub_div, div_self (pow_pos hq _).ne']
    · have hn : IsEmpty T := ⟨fun A ↦ hk (by
        have h := (Matrix.mulVec_injective_iff.mp A.property).fintype_card_le_finrank
        simpa only [finrank_fin_fun, Fintype.card_fin] using h)⟩
      simp

private lemma union_bound {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) : 1 - ∏ i ∈ s, (1 - a i) ≤ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    have h := ih (fun j hj ↦ ha j (mem_insert_of_mem hj))
    have h₁ := ha i (mem_insert_self ..)
    have h₂ : 0 ≤ ∑ j ∈ s, a j := sum_nonneg fun j hj ↦ (ha j (mem_insert_of_mem hj)).1
    nlinarith [mul_nonneg h₁.1 h₂,
      mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h₁.2)]

/-- **Finite failure bounds with excess packets.**
Let $q$ be the order of a finite field, $k\ge1$ the number of source symbols, and $\Delta\ge0$
the number of received packets beyond $k$. For independent uniform rows the failure probability
is at least $1/q^{\Delta+1}$ and at most $(1-q^{-k})/((q-1)q^\Delta)$. In particular the binary
failure lies between $2^{-(\Delta+1)}$ and $2^{-\Delta}$, strictly below the latter. The
subtractions in these probability estimates are real.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003), §50.5, Exercise 50.11, p. 595 (not read; unverified), for the binary
dense-fountain model and its approximate $2^{-\Delta}$ failure probability.

Independent support: J. Fulman and L. Goldstein, [*Stein’s method and the rank distribution of random matrices over finite fields*](https://arxiv.org/pdf/1211.0504v4), arXiv:1211.0504v4 (14 May 2015), §1, Eq. (1), and proof of Theorem 1.1, reprint pp. 1 and 11.
The paper records the finite zero-deficiency product for rectangular matrices. Its inequality
(13), p. 6, and the proof of the last claim of Lemma 2.3, pp. 7–8, bound
$1-\prod_{i=m+1}^{n}(1-q^{-i})$ by $\sum_{i=m+1}^{n}q^{-i}$ and then by $1/(q^{m+1}(1-1/q))$.
With $m=\Delta$ and $n=k+\Delta$ these are the two upper bounds here, the second in non-strict
form. -/
theorem failure_bounds (F : Type*) [Field F] [Fintype F] (k Δ : ℕ) (hk : 0 < k) :
    let q : ℝ := Fintype.card F
    let fail := 1 - success F k (k + Δ)
    1 / q ^ (Δ + 1) ≤ fail ∧ fail ≤ (1 - 1 / q ^ k) / ((q - 1) * q ^ Δ) ∧
      fail < 1 / ((q - 1) * q ^ Δ) := by
  intro q fail
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hpos := lt_trans zero_lt_one hq
  let a (i : Fin k) := q ^ i.val / q ^ (k + Δ)
  have ha (i : Fin k) : 0 ≤ a i ∧ a i ≤ 1 := by
    refine ⟨by dsimp [a]; positivity, (div_le_one (pow_pos hpos _)).mpr ?_⟩
    exact pow_le_pow_right₀ hq.le (by omega)
  have he : fail = 1 - ∏ i, (1 - a i) := by simp [fail, success_eq, a, q]
  have upper := union_bound univ a (fun i _ ↦ ha i)
  have hsum : ∑ i, a i = (1 - 1 / q ^ k) / ((q - 1) * q ^ Δ) := by
    dsimp [a]
    rw [← sum_div, Fin.sum_univ_eq_sum_range (fun i ↦ q ^ i), geom_sum_eq hq.ne', pow_add]
    field_simp
  rw [hsum, ← he] at upper
  refine ⟨?_, upper, upper.trans_lt ?_⟩
  · let i : Fin k := ⟨k - 1, by omega⟩
    have hle : ∏ j ∈ univ.erase i, (1 - a j) ≤ 1 :=
      prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (ha j).2) (fun j _ ↦ sub_le_self _ (ha j).1)
    have hp := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr (ha i).2)
    rw [mul_prod_erase _ (fun j ↦ 1 - a j) (mem_univ i), mul_one] at hp
    have hi : a i = 1 / q ^ (Δ + 1) := by
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      simp [a, i, pow_add, pow_succ]; field_simp
    rw [he, ← hi]; linarith
  · exact (div_lt_div_iff_of_pos_right (mul_pos (sub_pos.mpr hq) (pow_pos hpos _))).mpr
      (sub_lt_self _ (by positivity))

/-- **Square-system success strictly decreases with the number of sources.**
For any finite field of order $q$, write $p_k$ for unique-recovery probability with exactly
$k$ independent uniform rows and $k$ source symbols. The recurrence
$p_{k+1}=(1-q^{-(k+1)})p_k$ holds even at $k=0$, and the sequence is strictly decreasing.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003), §50.5, Exercise 50.11, p. 595 (not read; unverified), for the binary
dense-fountain model and its approximate $2^{-\Delta}$ failure probability.

Independent support: J. Fulman and L. Goldstein, [*Stein’s method and the rank distribution of random matrices over finite fields*](https://arxiv.org/pdf/1211.0504v4), arXiv:1211.0504v4 (14 May 2015), §1, Eq. (1), and proof of Theorem 1.1, reprint pp. 1 and 11.
The paper’s finite rank law includes square matrices. The proof of Theorem 1.1, p. 11, computes
$\prod_{i=m+1}^{m+n}(1-q^{-i})-\prod_{i=m+1}^{m+n+1}(1-q^{-i})
=q^{-(n+m+1)}\prod_{i=m+1}^{m+n}(1-q^{-i})$ for $n\ge1$. At $m=0$ this is the recurrence here. -/
theorem square_success (F : Type*) [Field F] [Fintype F] :
    let q : ℝ := Fintype.card F
    (∀ k : ℕ, success F (k + 1) (k + 1) = (1 - 1 / q ^ (k + 1)) * success F k k) ∧
      StrictAnti (fun k ↦ success F k k) := by
  intro q
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hpos := lt_trans zero_lt_one hq
  have hp (k : ℕ) : success F k k = ∏ i : Fin k, (1 - q ^ i.val / q ^ k) := by
    simpa only [ite_eq_left (le_refl k)] using (success_eq F k k).2
  have hr (k : ℕ) : success F (k + 1) (k + 1) = (1 - 1 / q ^ (k + 1)) * success F k k := by
    rw [hp, hp, Fin.prod_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ]
    congr 1
    apply prod_congr rfl
    intro i _
    rw [pow_succ, pow_succ q k, mul_div_mul_right _ _ hpos.ne']
  refine ⟨hr, strictAnti_nat_of_succ_lt fun k ↦ ?_⟩
  rw [hr]
  apply mul_lt_of_lt_one_left _ (sub_lt_self _ (by positivity))
  rw [hp]
  apply prod_pos
  intro i _
  exact sub_pos.mpr ((div_lt_one (pow_pos hpos _)).mpr (pow_lt_pow_right₀ hq i.isLt))

end Cslib.CodingTheory.DenseFountain
