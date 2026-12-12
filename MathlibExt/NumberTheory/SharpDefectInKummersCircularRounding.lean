/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib

/-! # Sharp quantitative circular rounding -/
namespace MetaMathlibExt
namespace CircularRounding
noncomputable section
open Finset
private def tri {n : ℕ} (f : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then f i j else 0

private def energy {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  tri (fun i j ↦ (x j - x i) ^ 2)

private def mean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i, x i) / n

private def var {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (n : ℝ) * (∑ i, (x i) ^ 2) - (∑ i, x i) ^ 2

private lemma triSq {n : ℕ} (x : Fin n → ℝ) : energy x = var x := by
  classical
  let T (i j : Fin n) := if i < j then (x j - x i) ^ 2 else 0;
  have pair (i j : Fin n) : T i j + T j i = (x j) ^ 2 + (x i) ^ 2 - 2 * x i * x j := by
    dsimp [T]; rcases lt_trichotomy i j with h | rfl | h <;> simp [*, lt_asymm] <;> ring
  have both : energy x + energy x = ∑ i : Fin n, ∑ j : Fin n, (T i j + T j i) := by
    dsimp only [energy, tri]; simp_rw [sum_add_distrib]; rw [sum_comm (f := fun i j ↦ T j i)]
  simp_rw [pair, sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum] at both;
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at both;
  simp only [← Finset.mul_sum, ← Finset.sum_mul] at both; dsimp [var]; linarith

private lemma centre {n : ℕ} (_N : 0 < n) (x : Fin n → ℝ) (a : ℝ) :
    (n : ℝ) * (∑ i, (x i - a) ^ 2) = energy x + ((∑ i, x i) - n * a) ^ 2 := by
  rw [triSq]; dsimp [var];
  have h (i : Fin n) : (x i - a) ^ 2 = (x i) ^ 2 - 2 * a * x i + a ^ 2 := by ring
  simp_rw [h]; rw [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum]; simp [sum_const]; ring

private lemma meanEnergy {n : ℕ} (N : 0 < n) (x : Fin n → ℝ) :
    energy x = (n : ℝ) * ∑ i, (x i - mean x) ^ 2 := by
  rw [centre N];
  have E : (n : ℝ) * mean x = ∑ i, x i := by
    dsimp [mean];
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast N.ne']
  rw [E]; ring

private lemma shiftE {n : ℕ} (x : Fin n → ℝ) (c : ℝ) : energy (fun i ↦ x i + c) = energy x :=
  by dsimp [energy, tri]; simp

private lemma permE {n : ℕ} (x : Fin n → ℝ) (e : Equiv.Perm (Fin n)) :
    energy (x ∘ e) = energy x := by
  simp only [triSq, var, Function.comp_apply];
  rw [Equiv.sum_comp e (fun i ↦ (x i) ^ 2), Equiv.sum_comp e x]

private def liftSet {n : ℕ} (x : Fin n → ℝ) : Set ℝ :=
  {r | ∃ z : Fin n → ℤ, r = energy (fun i ↦ x i + (z i : ℝ))}

private lemma hasMin {n : ℕ} (N : 0 < n) (x : Fin n → ℝ) (L : ∀ i, 0 ≤ x i)
    (H : ∀ i, x i < 1) : ∃ a, IsLeast (liftSet x) a := by
  classical
  let vv (f : Fin n → Fin 3) (i : Fin n) : ℝ := x i + ((f i).val : ℝ) - 1;
  let S : Finset ℝ := univ.image (fun f ↦ energy (vv f));
  have ne : S.Nonempty := univ_nonempty.image _; let a := S.min' ne;
  have ma : a ∈ S := min'_mem ..; use a; constructor
  · obtain ⟨f, _, F⟩ := mem_image.mp ma; use (fun i ↦ ((f i).val : ℤ) - 1); rw [← F]; congr 1;
    funext i; dsimp [vv]; push_cast; ring
  · rintro _ ⟨z, rfl⟩; let y (i : Fin n) : ℝ := x i + z i; let b := mean y;
    let u (i : Fin n) : ℤ := round (b - x i) - ⌊b⌋;
    have A (i : Fin n) : (-1 : ℤ) ≤ u i ∧ u i ≤ 1 := by
      have B := abs_le.mp (abs_sub_round (b - x i)); have C := Int.floor_le b;
      have D := Int.lt_floor_add_one b; have X := L i; have Y := H i; dsimp [u]; constructor
      · by_contra! Z;
        have Q : ((round (b - x i) : ℤ) : ℝ) ≤ (⌊b⌋ : ℝ) - 2 := by
          exact_mod_cast (show round (b - x i) ≤ ⌊b⌋ - 2 by omega)
        linarith
      · by_contra! Z;
        have Q : (⌊b⌋ : ℝ) + 2 ≤ round (b - x i) := by
          exact_mod_cast (show ⌊b⌋ + 2 ≤ round (b - x i) by omega)
        linarith
    let f (i : Fin n) : Fin 3 := ⟨(u i + 1).toNat, by have := A i; omega⟩;
    have V (i : Fin n) : vv f i = x i + (round (b - x i) : ℝ) - (⌊b⌋ : ℝ) := by
      dsimp only [vv, f];
      have C : ((u i + 1).toNat : ℝ) = ((u i : ℝ) + 1) := by
        exact_mod_cast (Int.toNat_of_nonneg (by have := A i; omega : 0 ≤ u i + 1))
      rw [C]; dsimp only [u]; push_cast; ring
    have S0 := min'_le S (energy (vv f)) (mem_image.mpr ⟨f, mem_univ _, rfl⟩); apply S0.trans;
    have U (i : Fin n) : (vv f i - (b - ⌊b⌋)) ^ 2 ≤ (y i - b) ^ 2 := by
      rw [V];
      have Q := sq_le_sq.mpr (round_le (b - x i) (z i));
      change
        (x i + ↑(round (b - x i)) - (⌊b⌋ : ℝ) - (b - (⌊b⌋ : ℝ))) ^ 2 ≤ (x i + ↑(z i) - b) ^ 2;
      nlinarith only [Q]
    have U' : (n : ℝ) * (∑ i, (vv f i - (b - ⌊b⌋)) ^ 2) ≤ n * (∑ i, (y i - b) ^ 2) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ ↦ U i)) (by positivity);
    rw [centre N, ← meanEnergy N] at U';
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) U'

private def idx {n : ℕ} (i : Fin n) : ℝ :=
  i.val

private lemma sums (n : ℕ) :
    (∑ i : Fin n, idx i) = (n : ℝ) * (n - 1) / 2 ∧
      (∑ i : Fin n, (idx i) ^ 2) = (n : ℝ) * (n - 1) * (2 * n - 1) / 6 :=
  by
  change (∑ i : Fin n, (i.val : ℝ)) = _ ∧ (∑ i : Fin n, (i.val : ℝ) ^ 2) = _;
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (i : ℝ)),
    Fin.sum_univ_eq_sum_range (fun i ↦ (i : ℝ) ^ 2)];
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih.1, ih.2]; push_cast
    constructor <;> ring

private lemma lin {n : ℕ} (x : Fin n → ℝ) :
    tri (fun i j ↦ x j - x i) = ∑ i, (2 * idx i - (n - 1)) * x i := by
  classical
  have E (i j : Fin n) :
    (if i < j then x j - x i else 0) =
      (if i < j then x j else 0) - (if i < j then x i else 0) :=
    by split_ifs <;> simp
  dsimp [tri]; simp_rw [E, sum_sub_distrib];
  rw [sum_comm (f := fun i j : Fin n ↦ if i < j then x j else 0), ← sum_sub_distrib];
  apply sum_congr rfl; intro i _;
  have A : (univ.filter (fun j : Fin n ↦ j < i)) = Iio i := by ext; simp
  have B : (univ.filter (fun j : Fin n ↦ i < j)) = Ioi i := by ext; simp
  rw [← sum_filter, ← sum_filter, A, B];
  simp only [sum_const, nsmul_eq_mul, Fin.card_Iio, Fin.card_Ioi]; dsimp [idx];
  rw [Nat.cast_sub (show i.val ≤ n - 1 by have := i.isLt; omega),
    Nat.cast_sub (show 1 ≤ n by have := i.isLt; omega)];
  push_cast; ring

private def boundary {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  if h : k = 0 then 0 else if j : k ≤ n then x ⟨k - 1, by omega⟩ else 1

private def gap {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :=
  boundary x (k + 1) - boundary x k

private def cut {n : ℕ} (x : Fin n → ℝ) (k : ℕ) (i : Fin n) : ℝ :=
  if i.val < k then x i + 1 else x i

private lemma inside {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : boundary x (i.val + 1) = x i := by
  simp [boundary, show i.val + 1 ≤ n by omega]

private lemma gapSum {n : ℕ} (x : Fin n → ℝ) (a : ℕ) :
    (∑ k ∈ range a, gap x k) = boundary x a := by
  unfold gap; rw [sum_range_sub];
  simp [boundary]

private lemma totG {n : ℕ} (x : Fin n → ℝ) : (∑ k ∈ range (n + 1), gap x k) = 1 := by
  rw [gapSum]; simp [boundary]

private lemma posG {n : ℕ} (x : Fin n → ℝ) (L : ∀ i, 0 ≤ x i) (H : ∀ i, x i < 1)
    (mono : Monotone x) (k : ℕ) : 0 ≤ gap x k := by
  unfold gap; apply sub_nonneg.mpr; by_cases z : k = 0
  · subst k; simp only [boundary];
    split_ifs <;>
      first
      | positivity
      | exact L _
  · by_cases v : k + 1 ≤ n
    · simp only [boundary, z, ↓reduceDIte, show k ≤ n by omega, Nat.add_eq_zero_iff,
        one_ne_zero, and_self, v, add_tsub_cancel_right]
      apply mono; change k - 1 ≤ k + 1 - 1; omega
    · by_cases q : k ≤ n
      · simp only [boundary, z, ↓reduceDIte, q, Nat.add_eq_zero_iff, one_ne_zero, and_self, v]
        exact (H _).le
      · simp [boundary, z, v, q]

private lemma between {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) (I : i < j) :
    (∑ k ∈ range (n + 1), if i.val < k ∧ k ≤ j.val then gap x k else 0) = x j - x i := by
  classical
  rw [← sum_filter];
  have F :
    (range (n + 1)).filter (fun k ↦ i.val < k ∧ k ≤ j.val) = Ico (i.val + 1) (j.val + 1) := by
    ext k; simp; omega
  rw [F, sum_Ico_eq_sub (fun k ↦ gap x k) (show i.val + 1 ≤ j.val + 1 by omega), gapSum,
    gapSum, inside, inside]

private lemma cutMoment {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) (I : i < j) :
    (∑ k ∈ range (n + 1), gap x k * (cut x k j - cut x k i) ^ 2) =
      (x j - x i) - (x j - x i) ^ 2 := by
  have P (k : ℕ) :
    gap x k * (cut x k j - cut x k i) ^ 2 =
      gap x k * (x j - x i) ^ 2 +
        (if i.val < k ∧ k ≤ j.val then gap x k else 0) * (1 - 2 * (x j - x i)) :=
    by
    unfold cut;
    split_ifs <;>
      first
      | omega
      | ring
  simp_rw [P]; rw [sum_add_distrib, ← sum_mul, ← sum_mul, between x i j I, totG]; ring

private lemma moments {n : ℕ} (x : Fin n → ℝ) :
    (∑ k ∈ range (n + 1), gap x k * energy (cut x k)) =
      tri (fun i j ↦ x j - x i) - energy x := by
  classical unfold energy tri; simp_rw [Finset.mul_sum, mul_ite, mul_zero];
  rw [sum_comm, ← sum_sub_distrib]; apply sum_congr rfl; intro i _;
  rw [sum_comm, ← sum_sub_distrib]; apply sum_congr rfl; intro j _;
  by_cases h : i < j <;> simp only [h, ite_true, ite_false, sum_const_zero, sub_self];
  exact cutMoment x i j h

private lemma defect {n : ℕ} (N : 0 < n) (x : Fin n → ℝ) :
    let z (i : Fin n) := x i - idx i / n;
    (∑ k ∈ range (n + 1), gap x k * energy (cut x k)) =
      ((n : ℝ) ^ 2 - 1) / 12 - n * ∑ i, (z i - mean z) ^ 2 := by
  intro z; rw [moments, lin, ← meanEnergy N, triSq, triSq]; let m : ℝ := n;
  have mn : m ≠ 0 := by dsimp [m]; exact_mod_cast N.ne'
  let B := ∑ i, x i * idx i; let X := ∑ i, x i; let Q := ∑ i, (x i) ^ 2
  have Z : (∑ i, z i) = X - (m * (m - 1) / 2) / m := by
    dsimp [z, X, m];
    rw [sum_sub_distrib, ← sum_div, (sums n).1]
  have W : (∑ i, (z i) ^ 2) = Q - 2 / m * B + (m * (m - 1) * (2 * m - 1) / 6) / m ^ 2 := by
    have e (i : Fin n) :
      (z i) ^ 2 = (x i) ^ 2 - (2 / m) * (x i * idx i) + (idx i) ^ 2 / m ^ 2 := by
      dsimp [z, m]; ring
    simp_rw [e]; rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div, (sums n).2]
  have U : (∑ i, (2 * idx i - (m - 1)) * x i) = 2 * B - (m - 1) * X := by
    dsimp [B, X];
    rw [mul_sum, mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro i _; ring
  unfold var; rw [W, Z, U]; change 2 * B - (m - 1) * X - (m * Q - X ^ 2) = _;
  change
    _ =
      (m ^ 2 - 1) / 12 -
        (m * (Q - 2 / m * B + (m * (m - 1) * (2 * m - 1) / 6) / m ^ 2) -
          (X - (m * (m - 1) / 2) / m) ^ 2);
  field_simp; ring

private lemma atGrid {n : ℕ} (N : 0 < n) (c : ℝ) :
    energy (fun i : Fin n ↦ c + idx i / n) = ((n : ℝ) ^ 2 - 1) / 12 := by
  have P (i : Fin n) : c + idx i / n = idx i / n + c := add_comm ..;
  simp_rw [P, shiftE, triSq]; unfold var;
  simp only [div_pow, ← sum_div, (sums n).1, (sums n).2];
  field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast N.ne']; ring

private lemma distinctEnergy {n : ℕ} (N : 0 < n) (g : Fin n → ℤ)
    (inj : Function.Injective g) :
    energy (fun i ↦ (g i : ℝ) / n) ≥ energy (fun i : Fin n ↦ idx i / n) := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero N.ne'
  let e := Tuple.sort g; let h := g ∘ e;
  have S : StrictMono h :=
    (Tuple.monotone_sort g).strictMono_of_injective (inj.comp e.injective);
  have slope : Monotone (fun i : Fin (n + 1) ↦ h i - (i.val : ℤ)) := by
    apply Fin.monotone_iff_le_succ.mpr; intro i; have H := S (Fin.castSucc_lt_succ (i := i));
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; omega
  rw [← permE (fun i ↦ (g i : ℝ) / (n + 1 : ℕ)) e]; unfold energy tri; apply sum_le_sum;
  intro i _; apply sum_le_sum; intro j _; split_ifs with I
  · have T := slope I.le; change h i - i.val ≤ h j - j.val at T;
    change
      (idx j / (n + 1 : ℕ) - idx i / (n + 1 : ℕ)) ^ 2 ≤
        ((h j : ℝ) / (n + 1 : ℕ) - (h i : ℝ) / (n + 1 : ℕ)) ^ 2;
    apply pow_le_pow_left₀;
    · apply sub_nonneg.mpr; apply div_le_div_of_nonneg_right _ (by positivity); dsimp [idx];
      exact_mod_cast (show i.val ≤ j.val from I.le)
    rw [← sub_div, ← sub_div]; apply div_le_div_of_nonneg_right _ (by positivity);
    dsimp [idx]; exact_mod_cast (show (j.val : ℤ) - i.val ≤ h j - h i by omega)
  · rfl

private def bound (n : ℕ) : ℝ :=
  ((n : ℝ) ^ 2 - 1) / 12

private lemma regularMin {n : ℕ} (N : 0 < n) (c : ℝ) :
    IsLeast (liftSet (fun i : Fin n ↦ c + idx i / n)) (bound n) := by
  constructor
  · use 0; simpa [bound] using (atGrid N c).symm
  · rintro _ ⟨z, rfl⟩; let f (i : Fin n) : ℤ := i.val + (n : ℤ) * z i;
    have inj : Function.Injective f := by
      intro i j h;
      change (i.val : ℤ) + (n : ℤ) * z i = (j.val : ℤ) + (n : ℤ) * z j at h;
      have E := congrArg (fun a : ℤ ↦ a % (n : ℤ)) h;
      simp only [Int.add_mul_emod_self_left] at E;
      have R (a : Fin n) : ((a.val : ℤ) % (n : ℤ)) = a.val :=
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast a.isLt);
      rw [R, R] at E; exact Fin.ext (by exact_mod_cast E)
    have S (i : Fin n) : c + idx i / n + (z i : ℝ) = (f i : ℝ) / n + c := by
      dsimp [idx, f];
      push_cast; field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast N.ne']; ring
    simp_rw [S]; rw [shiftE]; apply le_trans _ (distinctEnergy N f inj);
    have W := atGrid (n := n) N 0; simpa [bound] using W.ge

private lemma optimal {n : ℕ} (N : 0 < n) (x : Fin n → ℝ) (L : ∀ i, 0 ≤ x i)
    (H : ∀ i, x i < 1) (mono : Monotone x) :
    ∃ a,
      IsLeast (liftSet x) a ∧
        a ≤ (∑ k ∈ range (n + 1), gap x k * energy (cut x k)) ∧
          (a = bound n ↔ ∃ c : ℝ, ∀ i, x i = c + idx i / n) := by
  obtain ⟨a, le⟩ := hasMin N x L H;
  have mem (k : ℕ) : energy (cut x k) ∈ liftSet x := by
    use (fun i ↦ if i.val < k then 1 else 0); congr 1; funext i; dsimp [cut];
    split_ifs <;> simp
  have A : a ≤ ∑ k ∈ range (n + 1), gap x k * energy (cut x k) := by
    calc
      a = (∑ k ∈ range (n + 1), gap x k) * a := by rw [totG, one_mul]
      _ = ∑ k ∈ range (n + 1), gap x k * a := sum_mul ..
      _ ≤ _ :=
        sum_le_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (le.2 (mem k)) (posG x L H mono k))
  refine ⟨a, le, A, ?_⟩; constructor
  · intro E; let z (i : Fin n) := x i - idx i / n; rw [E, defect N] at A;
    have nn : 0 < (n : ℝ) := by exact_mod_cast N
    have Z : (∑ i : Fin n, (z i - mean z) ^ 2) = 0 := by
      have P : 0 ≤ ∑ i : Fin n, (z i - mean z) ^ 2 := sum_nonneg (fun i _ ↦ sq_nonneg _);
      change bound n ≤ bound n - (n : ℝ) * _ at A; nlinarith
    use mean z; intro i;
    have hi :=
      (sum_eq_zero_iff_of_nonneg (fun (i : Fin n) _ ↦ sq_nonneg (z i - mean z))).mp Z i
        (mem_univ i);
    dsimp only [z] at hi; have W := sq_eq_zero_iff.mp hi; linarith
  · rintro ⟨c, h⟩; rw [show x = fun i ↦ c + idx i / n from funext h] at le;
    exact le.unique (regularMin N c)

private lemma permSet {n : ℕ} (x : Fin n → ℝ) (e : Equiv.Perm (Fin n)) :
    liftSet (x ∘ e) = liftSet x := by
  ext a; constructor
  · rintro ⟨z, rfl⟩; use z ∘ e.symm; have H := permE (fun i ↦ x i + ((z (e.symm i)) : ℝ)) e;
    simpa [Function.comp_def] using H
  · rintro ⟨z, rfl⟩; use z ∘ e; exact (permE (fun i ↦ x i + (z i : ℝ)) e).symm

private def scaled {n q : ℕ} (v : Fin n → Fin q) (i : Fin n) : ℝ :=
  (v i).val / (q : ℝ)

private def extremal {n q : ℕ} (v : Fin n → Fin q) : Prop :=
  IsLeast (liftSet (scaled v)) (bound n)

private lemma pattern {n q : ℕ} (N : 2 ≤ n) (Q : 0 < q) (v : Fin n → Fin q) :
    extremal v ↔
      n ∣ q ∧
        ∃ a : Fin (q / n),
          ∃ e : Equiv.Perm (Fin n), ∀ i, (v i).val = a.val + (q / n) * (e i).val := by
  classical
  let e := Tuple.sort v; let y := scaled v ∘ e; have qp : 0 < (q : ℝ) := by exact_mod_cast Q
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have mono : Monotone y := by
    intro i j H;
    exact
      div_le_div_of_nonneg_right
        (by exact_mod_cast (show (v (e i)).val ≤ (v (e j)).val from Tuple.monotone_sort v H))
        qp.le
  have L (i : Fin n) : 0 ≤ y i := by dsimp [y, scaled]; positivity
  have H (i : Fin n) : y i < 1 := (div_lt_one qp).mpr (by exact_mod_cast (v (e i)).isLt)
  obtain ⟨m, B, _, E⟩ := optimal (by omega : 0 < n) y L H mono;
  have O : liftSet y = liftSet (scaled v) := permSet ..
  constructor
  · intro V; have T : m = bound n := B.unique (O ▸ V); obtain ⟨c, C⟩ := E.mp T;
    let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩;
    let a : ℕ := (v (e i0)).val;
    have val (i : Fin n) : n * (v (e i)).val = n * a + q * i.val := by
      have J := C i;
      have Z := C i0; dsimp only [y, scaled, Function.comp_apply, idx, i0] at Z;
      simp only [Nat.cast_zero, zero_div, add_zero] at Z;
      change ((v (e i)).val : ℝ) / q = c + i.val / n at J; rw [← Z] at J; field_simp at J;
      dsimp only [a];
      exact_mod_cast
        (by linear_combination J : (n : ℝ) * (v (e i)).val = n * (v (e i0)).val + q * i.val)
    have D : n ∣ q := by
      have P := val i1; change n * _ = _ + q * 1 at P; rw [mul_one] at P;
      exact
        (Nat.dvd_add_iff_right (dvd_mul_right n a)).mpr
          (show n ∣ n * a + q from P ▸ dvd_mul_right n _)
    obtain ⟨b, G⟩ := D;
    have div : q / n = b := by rw [G, Nat.mul_div_cancel_left _ (by omega)]
    have coords (i : Fin n) : (v (e i)).val = a + b * i.val := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < n); rw [val, G]; ring
    let last : Fin n := ⟨n - 1, by omega⟩;
    have lt : a < b := by
      have Z := (v (e last)).isLt; rw [coords] at Z; change a + b * (n - 1) < q at Z;
      rw [G] at Z; have P : n = (n - 1) + 1 := by omega
      nlinarith [congrArg (fun k : ℕ ↦ k * b) P]
    exact ⟨⟨b, G⟩, ⟨a, div ▸ lt⟩, e.symm, fun i ↦ by simpa [div] using coords (e.symm i)⟩
  · rintro ⟨D, a, g, h⟩; let c : ℝ := (a.val : ℝ) / q;
    have eq : scaled v = (fun i : Fin n ↦ c + idx i / n) ∘ g := by
      funext i; dsimp [scaled, c, idx]; rw [h i]; push_cast;
      have J : ((q / n : ℕ) : ℝ) * n = q := by exact_mod_cast Nat.div_mul_cancel D
      field_simp; linear_combination ((g i).val : ℝ) * J
    unfold extremal; rw [eq, permSet]; exact regularMin (by omega) c

private lemma gridCount (n q : ℕ) (N : 2 ≤ n) (Q : 0 < q) :
    Nat.card { v : Fin n → Fin q // extremal v } =
      if n ∣ q then (q / n) * n.factorial else 0 := by
  classical
  split_ifs with D
  · let b := q / n; have B : b * n = q := Nat.div_mul_cancel D;
    have pos : 0 < b := Nat.pos_of_ne_zero (fun Z ↦ Q.ne' (by rw [← B, Z, zero_mul]))
    let f (x : Fin b × Equiv.Perm (Fin n)) (i : Fin n) : Fin q :=
      ⟨x.1.val + b * (x.2 i).val, by
        have I := (x.2 i).isLt; have A := x.1.isLt;
        have H := Nat.mul_le_mul_left b (Nat.succ_le_of_lt I); rw [Nat.mul_succ] at H; omega⟩
    let F (x : Fin b × Equiv.Perm (Fin n)) : { v : Fin n → Fin q // extremal v } :=
      ⟨f x, (pattern N Q _).mpr ⟨D, x.1, x.2, fun _ ↦ rfl⟩⟩
    have inj : Function.Injective F := by
      rintro ⟨a, e⟩ ⟨c, g⟩ he;
      have h (i : Fin n) : a.val + b * (e i).val = c.val + b * (g i).val :=
        congrArg (fun z ↦ ((z : Fin n → Fin q) i).val) (congrArg Subtype.val he);
      have i0 : Fin n := ⟨0, by omega⟩;
      have eq : a = c := by
        apply Fin.ext; have r := congrArg (· % b) (h i0);
        simpa [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt c.isLt] using r
      subst c; congr 1; ext i; exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel (h i))
    have sur : Function.Surjective F := by
      rintro ⟨v, V⟩;
      obtain ⟨_, a, e, H⟩ := (pattern N Q v).mp V; use (a, e); apply Subtype.ext; funext i;
      exact Fin.ext (H i).symm
    rw [← Nat.card_congr (Equiv.ofBijective F ⟨inj, sur⟩), Nat.card_prod, Nat.card_fin,
      Nat.card_perm, Nat.card_fin]
  · apply Nat.card_eq_zero.mpr; left; constructor; rintro ⟨v, H⟩;
    exact D ((pattern N Q v).mp H).1

end
end CircularRounding
open CircularRounding Finset

/-- **Sharp defect and equality in Kummer’s circular rounding.**

Let $n\ge2$ and sort the fractional parts of $n$ real numbers as $x_0\le\cdots\le x_{n-1}$.
Choose integer translates of these representatives to minimize the sum of the squared
pairwise differences. Put $z_i=x_i-i/n$ and let $\bar z$ be their mean. Cutting the circle
at a uniformly chosen point gives mean energy $(n^2-1)/12-n\sum_i(z_i-\bar z)^2$:
each gap is weighted by its length, and the representatives before the cut increase by one.
The minimum is at most this mean; it reaches $(n^2-1)/12$ precisely when the residues
are equally spaced. When the $n$ numbers are restricted to multiples of $1/q$ with $q\ge1$, the
number of ordered choices of their residues attaining this bound is $(q/n)\,n!$ if $n$ divides $q$,
and zero otherwise.

Source: H. W. Lenstra, Jr., [Euclidean number fields 1](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1979a/art.pdf#page=8),
Mathematical Intelligencer 2 (1979), pp. 13–14, gives the sharp bound and the equally
spaced example. The exact defect, equality criterion and finite grid count are derived here. -/
public theorem sharp_defect_in_kummers_circular_rounding (n q : ℕ) (N : 2 ≤ n) (Q : 0 < q) :
    let energy (v : Fin n → ℝ) :=
      ∑ i : Fin n, ∑ j : Fin n, if i < j then (v j - v i) ^ 2 else 0
    let lifts (x : Fin n → ℝ) : Set ℝ :=
      {r | ∃ z : Fin n → ℤ, r = energy (fun i ↦ x i + (z i : ℝ))}
    let B := ((n : ℝ) ^ 2 - 1) / 12
    (∀ x : Fin n → ℝ,
        (∀ i, 0 ≤ x i) →
          (∀ i, x i < 1) →
            Monotone x →
              let z (i : Fin n) := x i - (i.val : ℝ) / n;
              let m := (∑ i, z i) / n
              let boundary (k : ℕ) :=
                if h : k = 0 then (0 : ℝ) else if j : k ≤ n then x ⟨k - 1, by omega⟩ else 1
              let avg :=
                ∑ k ∈ range (n + 1),
                  (boundary (k + 1) - boundary k) *
                    energy (fun i ↦ if i.val < k then x i + 1 else x i)
              avg = B - n * ∑ i, (z i - m) ^ 2 ∧
                ∃ a,
                  IsLeast (lifts x) a ∧
                    a ≤ avg ∧ (a = B ↔ ∃ c : ℝ, ∀ i, x i = c + (i.val : ℝ) / n)) ∧
      Nat.card { v : Fin n → Fin q // IsLeast (lifts (fun i ↦ ((v i).val : ℝ) / q)) B } =
        (if n ∣ q then (q / n) * n.factorial else 0) :=
  by
  refine ⟨?_, gridCount n q N Q⟩; intro x L H mono;
  exact ⟨defect (by omega) x, optimal (by omega) x L H mono⟩

end MetaMathlibExt
