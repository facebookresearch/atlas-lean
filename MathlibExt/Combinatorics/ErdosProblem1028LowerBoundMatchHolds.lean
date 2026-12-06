/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

/-!
# The matching lower bound for Erdős Problem 1028

This module defines subset imbalance, its minimum `H`, and `lowerBoundMatch`,
and proves `lowerBoundMatch_holds`.

For a colouring with values in `{-1, 1}`, second and fourth moments of finite
sign sums give an absolute-moment lower bound. Two ordered blocks of vertices
then give `n ^ (3 / 2) ≤ 96 * m` for `n ≥ 4` whenever every subset of `{1, …, n}`
has imbalance at most `m`. Applying this estimate to an optimizing colouring proves the
matching asymptotic lower bound on `H`.

Source: Erdos Problems #1028 (T. F. Bloom), accessed 2026-11-26,
https://www.erdosproblems.com/1028; formal-conjectures ErdosProblems/1028.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1028.lean.
-/

@[expose] public section

open Filter
open Finset
open scoped Asymptotics BigOperators

namespace MathlibExt.Combinatorics.ErdosProblem1028Wanted

/-- The imbalance of a finite set `X` under a colouring `f`. -/
def imbalance (f : ℕ → ℕ → ℤ) (X : Finset ℕ) : ℤ :=
  |∑ x ∈ X, ∑ y ∈ X.filter (fun y => x < y), f x y|

/-- `H n` is the minimum, over all colourings `f` of pairs from
`{1, …, n}` with values in `{-1, 1}`, of the largest imbalance of a subset
`X ⊆ {1, …, n}`. -/
noncomputable def H (n : ℕ) : ℕ :=
  sInf {m | ∃ f : ℕ → ℕ → ℤ, (∀ x y, f x y = 1 ∨ f x y = -1) ∧
    ∀ X ⊆ Finset.Icc 1 n, imbalance f X ≤ (m : ℤ)}

/-- The matching lower bound `n ^ (3 / 2) =O H` (established). -/
def lowerBoundMatch : Prop :=
  (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) =O[atTop]
    (fun n => (H n : ℝ))

private def sign {ι : Type*} (ω : ι → Bool) (i : ι) : ℝ :=
  if ω i then 1 else -1

private lemma sign_sq {ι : Type*} (ω : ι → Bool) (i : ι) : sign ω i ^ 2 = 1 := by
  cases h : ω i <;> norm_num [sign, h]

private lemma avg_cancel {ι : Type*} [DecidableEq ι] [Fintype ι] (s : Finset ι) (i : ι)
    (hi : i ∉ s) (a : ι → ℝ) (g : ℝ → ℝ) :
    (𝔼 ω : ι → Bool, sign ω i * g (∑ j ∈ s, a j * sign ω j)) = 0 := by
  classical
  let neg : Bool ≃ Bool := ⟨Bool.not, Bool.not,
    fun b => by cases b <;> rfl, fun b => by cases b <;> rfl⟩
  let e : (ι → Bool) ≃ (ι → Bool) :=
    Equiv.piCongrRight fun j => if j = i then neg else Equiv.refl Bool
  have hsign (ω : ι → Bool) : sign (e ω) i = -sign ω i := by
    cases h : ω i <;> simp [sign, e, neg, h]
  have hsum (ω : ι → Bool) :
      (∑ j ∈ s, a j * sign (e ω) j) = ∑ j ∈ s, a j * sign ω j := by
    apply sum_congr rfl
    intro j hj
    have hji : j ≠ i := by rintro rfl; exact hi hj
    simp [sign, e, hji]
  have heq := e.sum_comp (fun ω => sign ω i * g (∑ j ∈ s, a j * sign ω j))
  have hzero : (∑ ω : ι → Bool, sign ω i * g (∑ j ∈ s, a j * sign ω j)) = 0 := by
    simp only [hsign, hsum, neg_mul, sum_neg_distrib] at heq
    linarith
  rw [Finset.expect_eq_sum_div_card, hzero]
  simp

private lemma avg_moments {ι : Type*} [DecidableEq ι] [Fintype ι] (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, a i ^ 2 = 1) :
    (𝔼 ω : ι → Bool, (∑ i ∈ s, a i * sign ω i) ^ 2) = s.card ∧
    (𝔼 ω : ι → Bool, (∑ i ∈ s, a i * sign ω i) ^ 4) =
      3 * (s.card : ℝ) ^ 2 - 2 * s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨h2, h4⟩ := ih (fun j hj => ha j (mem_insert_of_mem hj))
    have hai := ha i (mem_insert_self i s)
    have hsq (ω : ι → Bool) : (a i * sign ω i) ^ 2 = 1 := by
      rw [mul_pow, hai, sign_sq, one_mul]
    have hc1 := avg_cancel s i hi a (fun t => t)
    have hc3 := avg_cancel s i hi a (fun t => t ^ 3)
    have hp2 : (𝔼 ω : ι → Bool, (∑ j ∈ insert i s, a j * sign ω j) ^ 2) =
        (𝔼 ω : ι → Bool, (∑ j ∈ s, a j * sign ω j) ^ 2) +
        2 * a i * (𝔼 ω : ι → Bool, sign ω i * (∑ j ∈ s, a j * sign ω j)) + 1 := by
      calc
        _ = (𝔼 ω : ι → Bool, ((∑ j ∈ s, a j * sign ω j) ^ 2 +
            (2 * a i) * (sign ω i * (∑ j ∈ s, a j * sign ω j)) + 1)) := by
          apply Finset.expect_congr rfl
          intro ω _
          rw [sum_insert hi]
          nlinarith [hsq ω]
        _ = _ := by
          rw [Finset.expect_add_distrib, Finset.expect_add_distrib,
            ← Finset.mul_expect, Fintype.expect_const]
    have hp4 : (𝔼 ω : ι → Bool, (∑ j ∈ insert i s, a j * sign ω j) ^ 4) =
        (𝔼 ω : ι → Bool, (∑ j ∈ s, a j * sign ω j) ^ 4) +
        4 * a i * (𝔼 ω : ι → Bool, sign ω i * (∑ j ∈ s, a j * sign ω j) ^ 3) +
        6 * (𝔼 ω : ι → Bool, (∑ j ∈ s, a j * sign ω j) ^ 2) +
        4 * a i * (𝔼 ω : ι → Bool, sign ω i * (∑ j ∈ s, a j * sign ω j)) + 1 := by
      calc
        _ = (𝔼 ω : ι → Bool, ((∑ j ∈ s, a j * sign ω j) ^ 4 +
            (4 * a i) * (sign ω i * (∑ j ∈ s, a j * sign ω j) ^ 3) +
            6 * (∑ j ∈ s, a j * sign ω j) ^ 2 +
            (4 * a i) * (sign ω i * (∑ j ∈ s, a j * sign ω j)) + 1)) := by
          apply Finset.expect_congr rfl
          intro ω _
          rw [sum_insert hi]
          have ht3 : (a i * sign ω i) ^ 3 = a i * sign ω i := by
            rw [pow_succ, hsq, one_mul]
          have ht4 : (a i * sign ω i) ^ 4 = 1 := by
            rw [show 4 = 2 * 2 by rfl, pow_mul, hsq, one_pow]
          linear_combination
            (6 * (∑ j ∈ s, a j * sign ω j) ^ 2) * (hsq ω) +
            (4 * (∑ j ∈ s, a j * sign ω j)) * ht3 + ht4
        _ = _ := by simp only [Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const]
    constructor
    · simpa [hc1, h2, card_insert_of_notMem hi] using hp2
    · rw [hp4, hc1, hc3, h2, h4, card_insert_of_notMem hi]
      push_cast
      ring

private lemma avg_abs_lower {ι : Type*} [DecidableEq ι] [Fintype ι] (a : ι → ℝ)
    (ha : ∀ i, a i ^ 2 = 1) :
    Real.sqrt (Fintype.card ι) / 2 ≤
      𝔼 ω : ι → Bool, |∑ i, a i * sign ω i| := by
  classical
  obtain ⟨h2, h4⟩ := avg_moments univ a (fun i _ => ha i)
  simp only [card_univ] at h2 h4
  set k := (Fintype.card ι : ℝ)
  set r := Real.sqrt k
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = k := Real.sq_sqrt hk
  have hpoint (t : ℝ) : 12 * k * t ^ 2 ≤ t ^ 4 + 16 * k * r * |t| := by
    have hprod := mul_nonneg
      (mul_nonneg (abs_nonneg t) (by positivity : 0 ≤ |t| + 4 * r))
      (sq_nonneg (|t| - 2 * r))
    nlinarith [sq_abs t]
  have he := Finset.expect_le_expect (s := univ)
    (fun ω (_ : ω ∈ (univ : Finset (ι → Bool))) => hpoint (∑ i, a i * sign ω i))
  simp only [Finset.expect_add_distrib, ← Finset.mul_expect, h2, h4] at he
  have hnonneg : 0 ≤ (𝔼 ω : ι → Bool, |∑ i, a i * sign ω i|) :=
    Finset.expect_nonneg (fun _ _ => abs_nonneg _)
  by_cases hk0 : k = 0
  · have hr0 : r = 0 := by dsimp [r]; rw [hk0, Real.sqrt_zero]
    simpa [hr0] using hnonneg
  · have hkpos : 0 < k := lt_of_le_of_ne hk (Ne.symm hk0)
    have hrpos : 0 < r := Real.sqrt_pos.2 hkpos
    apply le_of_not_gt
    intro hlt
    have hm := mul_lt_mul_of_pos_left hlt (show 0 < 16 * k * r by positivity)
    nlinarith [sq_nonneg k]

private lemma cross_bound (n m : ℕ) (f : ℕ → ℕ → ℤ)
    (hf : ∀ X ⊆ Finset.Icc 1 n, imbalance f X ≤ (m : ℤ))
    (P Q : Finset ℕ) (hP : P ⊆ Finset.Icc 1 n) (hQ : Q ⊆ Finset.Icc 1 n)
    (hPQ : ∀ p ∈ P, ∀ q ∈ Q, p < q) :
    |∑ p ∈ P, ∑ q ∈ Q, f p q| ≤ 3 * (m : ℤ) := by
  have hdis : Disjoint P Q := Finset.disjoint_left.2 fun x hxP hxQ =>
    (Nat.lt_irrefl x) (hPQ x hxP x hxQ)
  have hcross : (∑ p ∈ P, ∑ q ∈ Q, if p < q then f p q else 0) =
      ∑ p ∈ P, ∑ q ∈ Q, f p q := by
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro q hq
    simp [hPQ p hp q hq]
  have hrev : (∑ q ∈ Q, ∑ p ∈ P, if q < p then f q p else 0) = 0 := by
    apply sum_eq_zero
    intro q hq
    apply sum_eq_zero
    intro p hp
    simp [Nat.not_lt_of_ge (Nat.le_of_lt (hPQ p hp q hq))]
  have hsum : (∑ x ∈ P ∪ Q, ∑ y ∈ P ∪ Q, if x < y then f x y else 0) =
      (∑ x ∈ P, ∑ y ∈ P, if x < y then f x y else 0) +
      (∑ x ∈ Q, ∑ y ∈ Q, if x < y then f x y else 0) +
      ∑ p ∈ P, ∑ q ∈ Q, f p q := by
    simp only [sum_union hdis, sum_add_distrib]
    rw [hcross, hrev]
    ring
  have hp := hf P hP
  have hq := hf Q hQ
  have hu := hf (P ∪ Q) (Finset.union_subset hP hQ)
  simp only [imbalance, sum_filter] at hp hq hu
  rw [hsum] at hu
  apply abs_le.2
  obtain ⟨hp1, hp2⟩ := abs_le.1 hp
  obtain ⟨hq1, hq2⟩ := abs_le.1 hq
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  constructor <;> linarith

private lemma H_witness (n : ℕ) :
    ∃ f : ℕ → ℕ → ℤ, (∀ x y, f x y = 1 ∨ f x y = -1) ∧
      ∀ X ⊆ Finset.Icc 1 n, imbalance f X ≤ (H n : ℤ) := by
  apply Nat.sInf_mem (s := {m | ∃ f : ℕ → ℕ → ℤ,
    (∀ x y, f x y = 1 ∨ f x y = -1) ∧
    ∀ X ⊆ Finset.Icc 1 n, imbalance f X ≤ (m : ℤ)})
  refine ⟨n ^ 2, (fun _ _ => 1), (fun _ _ => Or.inl rfl), ?_⟩
  intro X hX
  have hc : X.card ≤ n := by
    have h := card_le_card hX
    simpa using h
  have hsum : (∑ x ∈ X, ((X.filter fun y => x < y).card : ℤ)) ≤
      (X.card : ℤ) ^ 2 := by
    calc
      _ ≤ ∑ _x ∈ X, (X.card : ℤ) := by
        apply sum_le_sum
        intro x _
        exact_mod_cast card_filter_le X (fun y => x < y)
      _ = _ := by simp [sq]
  have hnonneg : 0 ≤ ∑ x ∈ X, ((X.filter fun y => x < y).card : ℤ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  simp only [imbalance, sum_const, nsmul_eq_mul, mul_one]
  rw [abs_of_nonneg hnonneg]
  exact hsum.trans (by exact_mod_cast Nat.pow_le_pow_left hc 2)

private lemma row_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℝ) (D : ℝ)
    (hA : ∀ P : Finset ι, ∀ Q : Finset κ, |∑ i ∈ P, ∑ j ∈ Q, A i j| ≤ D)
    (ω : ι → Bool) : (∑ j, |∑ i, A i j * sign ω i|) ≤ 4 * D := by
  classical
  let R (j : κ) := ∑ i, A i j * sign ω i
  let P := univ.filter fun i => ω i = true
  let P' := univ.filter fun i => ω i ≠ true
  let Q := univ.filter fun j => 0 ≤ R j
  let Q' := univ.filter fun j => ¬0 ≤ R j
  have hrow (j : κ) : R j = (∑ i ∈ P, A i j) - ∑ i ∈ P', A i j := by
    simp only [R, P, P', sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    cases hi : ω i <;> simp [sign, hi]
  have habs : (∑ j, |R j|) = (∑ j ∈ Q, R j) - ∑ j ∈ Q', R j := by
    simp only [Q, Q', sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    by_cases hj : 0 ≤ R j
    · simp [hj, abs_of_nonneg hj]
    · simp [hj, abs_of_neg (lt_of_not_ge hj)]
  have hswap (U : Finset ι) (V : Finset κ) :
      (∑ j ∈ V, ∑ i ∈ U, A i j) = ∑ i ∈ U, ∑ j ∈ V, A i j := sum_comm
  change (∑ j, |R j|) ≤ _
  rw [habs]
  simp only [hrow, sum_sub_distrib, hswap]
  obtain ⟨h1, h2⟩ := abs_le.1 (hA P Q)
  obtain ⟨h3, h4⟩ := abs_le.1 (hA P' Q)
  obtain ⟨h5, h6⟩ := abs_le.1 (hA P Q')
  obtain ⟨h7, h8⟩ := abs_le.1 (hA P' Q')
  linarith

private lemma block_rectangle_bound (n k l m : ℕ) (hkl : k + l ≤ n)
    (f : ℕ → ℕ → ℤ)
    (hf : ∀ X ⊆ Finset.Icc 1 n, imbalance f X ≤ (m : ℤ))
    (P : Finset (Fin k)) (Q : Finset (Fin l)) :
    |∑ i ∈ P, ∑ j ∈ Q, (f (i.val + 1) (k + j.val + 1) : ℝ)| ≤
      3 * (m : ℝ) := by
  let a : Fin k ↪ ℕ := ⟨fun i => i.val + 1, fun i j h => by
    change i.val + 1 = j.val + 1 at h
    exact Fin.ext (Nat.add_right_cancel h)⟩
  let b : Fin l ↪ ℕ := ⟨fun j => k + j.val + 1, fun i j h => by
    change k + i.val + 1 = k + j.val + 1 at h
    exact Fin.ext (Nat.add_left_cancel (Nat.add_right_cancel h))⟩
  have hk : k ≤ n := by omega
  have hP (P : Finset (Fin k)) : P.map a ⊆ Finset.Icc 1 n := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_map.1 hx
    apply mem_Icc.2
    change 1 ≤ i.val + 1 ∧ i.val + 1 ≤ n
    have := i.isLt
    omega
  have hQ (Q : Finset (Fin l)) : Q.map b ⊆ Finset.Icc 1 n := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hx
    apply mem_Icc.2
    change 1 ≤ k + j.val + 1 ∧ k + j.val + 1 ≤ n
    have := j.isLt
    omega
  have h := cross_bound n m f hf (P.map a) (Q.map b) (hP P) (hQ Q) (by
      intro x hx y hy
      obtain ⟨i, hi, rfl⟩ := mem_map.1 hx
      obtain ⟨j, hj, rfl⟩ := mem_map.1 hy
      change i.val + 1 < k + j.val + 1
      have := i.isLt
      omega)
  simp only [sum_map] at h
  change |∑ i ∈ P, ∑ j ∈ Q, (f (a i) (b j) : ℝ)| ≤ _
  exact_mod_cast h

private lemma quantitative_bound (n m : ℕ) (hn : 4 ≤ n) (f : ℕ → ℕ → ℤ)
    (hsign : ∀ x y, f x y = 1 ∨ f x y = -1)
    (hf : ∀ X ⊆ Finset.Icc 1 n, imbalance f X ≤ (m : ℤ)) :
    (n : ℝ) ^ (3 / 2 : ℝ) ≤ 96 * (m : ℝ) := by
  classical
  let k := n / 2
  let l := n - k
  let A (i : Fin k) (j : Fin l) : ℝ := f (i.val + 1) (k + j.val + 1)
  have hA (P : Finset (Fin k)) (Q : Finset (Fin l)) :
      |∑ i ∈ P, ∑ j ∈ Q, A i j| ≤ 3 * (m : ℝ) :=
    block_rectangle_bound n k l m (by dsimp [l]; have := Nat.div_le_self n 2; omega)
      f hf P Q
  have hrow (j : Fin l) : Real.sqrt k / 2 ≤
      𝔼 ω : Fin k → Bool, |∑ i, A i j * sign ω i| := by
    simpa only [Fintype.card_fin] using avg_abs_lower (fun i : Fin k => A i j) (by
      intro i
      rcases hsign (i.val + 1) (k + j.val + 1) with h | h <;> simp [A, h])
  have hlow : (l : ℝ) * Real.sqrt k / 2 ≤
      𝔼 ω : Fin k → Bool, ∑ j, |∑ i, A i j * sign ω i| := by
    rw [Finset.expect_sum_comm]
    have h := sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin l))) => hrow j)
    simpa [mul_div_assoc] using h
  have hupp : (𝔼 ω : Fin k → Bool, ∑ j, |∑ i, A i j * sign ω i|) ≤
      12 * (m : ℝ) := by
    apply Finset.expect_le univ_nonempty
    intro ω _
    simpa only [← mul_assoc, (by norm_num : (4 : ℝ) * 3 = 12)] using
      row_bound A (3 * (m : ℝ)) hA ω
  have hn4k : n ≤ 4 * k := by dsimp [k]; omega
  have hn2l : n ≤ 2 * l := by dsimp [l, k]; omega
  have hns : Real.sqrt n ≤ 2 * Real.sqrt k := by
    have hnk : (n : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hn4k
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (Nat.cast_nonneg k),
      Real.sqrt_nonneg (n : ℝ), Real.sqrt_nonneg (k : ℝ)]
  have hnl : (n : ℝ) ≤ 2 * (l : ℝ) := by exact_mod_cast hn2l
  have hprod := mul_le_mul hnl hns (Real.sqrt_nonneg _) (by positivity)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hnpos,
    Real.rpow_one, ← Real.sqrt_eq_rpow]
  nlinarith [hlow.trans hupp]

/--
Resolved true: All four targets are established bounds on H(n), the minimum over +-1 colourings
of the pairs of {1..n} of the maximum subset imbalance. Erdos [Er63d] proved n/4 <= H(n) <<
n^{3/2}, and Erdos-Spencer [ErSp71] proved H(n) >> n^{3/2}. Lean sums f(x,y) over x<y, the
standard unordered-pair reading; with ordered pairs and asymmetric f the source formula would
make H trivially 0, so the unordered reading is the intended one. A Lean proof of the upstream
statement is also linked from formal-conjectures. This records external mathematics; no external
Lean proof was replayed or imported by this migration. This target holds: n^{3/2} =O(H):
Erdos-Spencer [ErSp71]. Source: Erdos Problems #1028 (T. F. Bloom), accessed 2026-11-26,
https://www.erdosproblems.com/1028; formal-conjectures ErdosProblems/1028.lean, research solved,
formal_proof link to plby/lean-proofs src/v4.29.1/ErdosProblems/Erdos1028.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1028.lean.
Moved from `OpenConjectures/Combinatorics/ErdosProblem1028`.
-/
public theorem lowerBoundMatch_holds : lowerBoundMatch := by
  apply Asymptotics.IsBigO.of_bound 96
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  obtain ⟨f, hsign, hf⟩ := H_witness n
  simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)] using quantitative_bound n (H n) hn f hsign hf

end MathlibExt.Combinatorics.ErdosProblem1028Wanted
