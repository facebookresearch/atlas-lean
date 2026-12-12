/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.LinearAlgebra.Matrix.WeakErgodicityHilbertMetricForwardProductLe

/-!
# Weak ergodicity under changing projection matrices

This module defines forward products, population normalization, and ergodic sets, and proves
that normalized projections of nonzero nonnegative populations converge to each other when
`n > 0` and the projection sequence belongs to an ergodic set with `q > 0` and `R > 0`.
Positive blocks of length `q` uniformly contract intervals comparing projected populations;
normalization turns the shrinking intervals into convergence in norm.

Sources: A. López, *Problems in Stable Population Theory*, Office of Population Research,
Princeton (1961), chs. III–IV; J. E. Cohen, "Ergodicity of age structure in populations with
Markovian vital rates, II", Adv. Appl. Probab. 9 (1977) 18–37, p. 19; J. E. Cohen,
"Multiregional age-structured populations with changing rates: weak and stochastic ergodic
theorems" (1982), §3, pp. 481–484, citing J. Hajnal (1976) for ergodic sets and
Golubitsky, Keeler and Rothschild (1975) for the uniform contraction.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.WeakErgodicityWanted

open Matrix Filter Topology

variable {n : ℕ}

/-- The `ℓ¹` normalization `y / ∑_i |y_i|` of a population vector (the age structure). -/
noncomputable def normalize (y : Fin n → ℝ) : Fin n → ℝ :=
  (∑ i, |y i|)⁻¹ • y

private theorem mulVec_bounds {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {y z : Fin n → ℝ} {a b : ℝ}
    (hlo : ∀ j, a * z j ≤ y j) (hhi : ∀ j, y j ≤ b * z j) :
    (∀ i, a * (M *ᵥ z) i ≤ (M *ᵥ y) i) ∧
      (∀ i, (M *ᵥ y) i ≤ b * (M *ᵥ z) i) := by
  constructor
  · intro i
    calc
      a * (M *ᵥ z) i = ∑ j, M i j * (a * z j) := by
        simp only [mulVec, dotProduct, Finset.mul_sum]; congr 1; ext j; ring
      _ ≤ (M *ᵥ y) i := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hlo j) (hM i j)
  · intro i
    calc
      (M *ᵥ y) i ≤ ∑ j, M i j * (b * z j) := by
        change (∑ j, M i j * y j) ≤ _
        exact Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hhi j) (hM i j)
      _ = b * (M *ᵥ z) i := by
        simp only [mulVec, dotProduct, Finset.mul_sum]; congr 1; ext j; ring

private theorem mulVec_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, 0 < M i j) {w : Fin n → ℝ} (hw : 0 ≤ w) (hw0 : w ≠ 0) :
    ∀ i, 0 < (M *ᵥ w) i := by
  have hex : ∃ j, 0 < w j := by
    by_contra h
    push Not at h
    apply hw0
    exact funext fun j => le_antisymm (h j) (hw j)
  obtain ⟨j, hj⟩ := hex
  intro i
  exact (Finset.sum_pos_iff_of_nonneg fun k _ =>
    mul_nonneg (hM i k).le (hw k)).2 ⟨j, Finset.mem_univ _, mul_pos (hM i j) hj⟩

private theorem contract_bounds {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hr : ∀ i j k, c * M i k ≤ M i j)
    {y z : Fin n → ℝ} (hz : ∀ j, 0 < z j) {a b : ℝ}
    (hlo : ∀ j, a * z j ≤ y j) (hhi : ∀ j, y j ≤ b * z j) :
    ∃ a' b' : ℝ, a ≤ a' ∧ b' ≤ b ∧
      b' - a' = (1 - c) * (b - a) ∧
      (∀ i, a' * (M *ᵥ z) i ≤ (M *ᵥ y) i) ∧
      (∀ i, (M *ᵥ y) i ≤ b' * (M *ᵥ z) i) := by
  let S := ∑ j, z j
  let T := ∑ j, y j
  have hS : 0 < S := Finset.sum_pos (fun j _ => hz j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have ha : a * S ≤ T := by
    simpa only [S, T, Finset.mul_sum] using Finset.sum_le_sum (fun j _ => hlo j)
  have hb : T ≤ b * S := by
    simpa only [S, T, Finset.mul_sum] using Finset.sum_le_sum (fun j _ => hhi j)
  have ha' : a ≤ T / S := (le_div_iff₀ hS).2 ha
  have hb' : T / S ≤ b := (div_le_iff₀ hS).2 hb
  have hres (i j : Fin n) : 0 ≤ M i j - c * (M *ᵥ z) i / S := by
    have hs : c * (M *ᵥ z) i ≤ M i j * S := by
      calc
        c * (M *ᵥ z) i = ∑ k, (c * M i k) * z k := by
          simp only [mulVec, dotProduct, Finset.mul_sum]; congr 1; ext k; ring
        _ ≤ ∑ k, M i j * z k := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right (hr i j k) (hz k).le
        _ = M i j * S := by simp only [S, Finset.mul_sum]
    exact sub_nonneg.2 ((div_le_iff₀ hS).2 hs)
  refine ⟨(1 - c) * a + c * (T / S), (1 - c) * b + c * (T / S), ?_, ?_, by ring, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · intro i
    have hs := Finset.sum_nonneg (s := Finset.univ) fun j _ =>
      mul_nonneg (hres i j) (sub_nonneg.2 (hlo j))
    have hid : (∑ j, (M i j - c * (M *ᵥ z) i / S) * (y j - a * z j)) =
        (M *ᵥ y) i - ((1 - c) * a + c * (T / S)) * (M *ᵥ z) i := by
      calc
        _ = ∑ j, (M i j * y j - a * (M i j * z j) -
            (c * (M *ᵥ z) i / S) * y j + ((c * (M *ᵥ z) i / S) * a) * z j) := by
          apply Finset.sum_congr rfl; intro j _; ring
        _ = (M *ᵥ y) i - a * (M *ᵥ z) i - (c * (M *ᵥ z) i / S) * T +
            ((c * (M *ᵥ z) i / S) * a) * S := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rfl
        _ = _ := by field_simp [hS.ne']; ring
    rw [hid] at hs
    exact sub_nonneg.1 hs
  · intro i
    have hs := Finset.sum_nonneg (s := Finset.univ) fun j _ =>
      mul_nonneg (hres i j) (sub_nonneg.2 (hhi j))
    have hid : (∑ j, (M i j - c * (M *ᵥ z) i / S) * (b * z j - y j)) =
        ((1 - c) * b + c * (T / S)) * (M *ᵥ z) i - (M *ᵥ y) i := by
      calc
        _ = ∑ j, (b * (M i j * z j) - M i j * y j -
            ((c * (M *ᵥ z) i / S) * b) * z j + (c * (M *ᵥ z) i / S) * y j) := by
          apply Finset.sum_congr rfl; intro j _; ring
        _ = b * (M *ᵥ z) i - (M *ᵥ y) i - ((c * (M *ᵥ z) i / S) * b) * S +
            (c * (M *ᵥ z) i / S) * T := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rfl
        _ = _ := by field_simp [hS.ne']; ring
    rw [hid] at hs
    exact sub_nonneg.1 hs

private theorem mul_nonneg {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hN : ∀ i j, 0 ≤ N i j) :
    ∀ i j, 0 ≤ (M * N) i j := by
  intro i j
  change 0 ≤ ∑ k, M i k * N k j
  exact Finset.sum_nonneg fun k _ => _root_.mul_nonneg (hM i k) (hN k j)

private theorem mul_ratio {n : ℕ} (hn : 0 < n)
    {M N : Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hN : ∀ i j, 0 ≤ N i j) {c d : ℝ} (hd : 0 ≤ d)
    (hrM : ∀ i j k l, 0 < M i j → c * M k l ≤ M i j)
    (hrN : ∀ i j k l, 0 < N i j → d * N k l ≤ N i j) :
    ∀ i j k l, 0 < (M * N) i j → (c * d / n) * (M * N) k l ≤ (M * N) i j := by
  intro i j k l hij
  change 0 < ∑ a, M i a * N a j at hij
  obtain ⟨a, _, ha⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun a _ => _root_.mul_nonneg (hM i a) (hN a j))).1 hij
  have hma : 0 < M i a := by
    by_contra h
    have he : M i a = 0 := le_antisymm (le_of_not_gt h) (hM i a)
    simp only [he, zero_mul] at ha
    exact lt_irrefl _ ha
  have hna : 0 < N a j := by
    by_contra h
    have he : N a j = 0 := le_antisymm (le_of_not_gt h) (hN a j)
    simp only [he, mul_zero] at ha
    exact lt_irrefl _ ha
  have hterm : M i a * N a j ≤ (M * N) i j := by
    change M i a * N a j ≤ ∑ b, M i b * N b j
    exact Finset.single_le_sum (fun b _ => _root_.mul_nonneg (hM i b) (hN b j))
      (Finset.mem_univ a)
  have hbound : ∀ b, c * d * (M k b * N b l) ≤ (M * N) i j := by
    intro b
    calc
      c * d * (M k b * N b l) = (c * M k b) * (d * N b l) := by ring
      _ ≤ M i a * N a j := mul_le_mul (hrM i a k b hma) (hrN a j b l hna)
        (_root_.mul_nonneg hd (hN b l)) (hM i a)
      _ ≤ (M * N) i j := hterm
  have hs : c * d * (M * N) k l ≤ (n : ℝ) * (M * N) i j := by
    calc
      _ = ∑ b : Fin n, c * d * (M k b * N b l) := by
        simp only [Matrix.mul_apply, Finset.mul_sum]
      _ ≤ ∑ _b : Fin n, (M * N) i j := Finset.sum_le_sum fun b _ => hbound b
      _ = _ := by simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    (c * d / (n : ℝ)) * (M * N) k l = (c * d * (M * N) k l) / n := by ring
    _ ≤ (M * N) i j := (div_le_iff₀ hn').2 (by simpa only [mul_comm] using hs)

private theorem forwardProduct_nonneg {n : ℕ} {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    {q : ℕ} {R : ℝ} (hX : IsErgodicSet X q R) (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ t, A t ∈ X) : ∀ t i j, 0 ≤ forwardProduct A t i j := by
  intro t
  induction t with
  | zero => intro i j; simp [forwardProduct, Matrix.one_apply]; split_ifs <;> norm_num
  | succ t ih => exact mul_nonneg (hX.nonneg _ (hA t)) ih

private theorem forwardProduct_ratio {n : ℕ} (hn : 0 < n)
    {X : Set (Matrix (Fin n) (Fin n) ℝ)} {q : ℕ} {R : ℝ} (hX : IsErgodicSet X q R)
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (hA : ∀ t, A t ∈ X) :
    ∀ t i j k l, 0 < forwardProduct A t i j →
      (R / n) ^ t * forwardProduct A t k l ≤ forwardProduct A t i j := by
  intro t
  induction t with
  | zero =>
    intro i j k l hij
    simp only [forwardProduct, pow_zero, one_mul, Matrix.one_apply] at hij ⊢
    split_ifs at hij ⊢ <;> norm_num at *
  | succ t ih =>
    intro i j k l hij
    have h := mul_ratio hn (hX.nonneg _ (hA t)) (forwardProduct_nonneg hX A hA t)
      (pow_nonneg (div_nonneg hX.pos_R.le (Nat.cast_nonneg n)) t)
      (hX.ratio _ (hA t)) ih i j k l hij
    have heq : R * (R / (n : ℝ)) ^ t / n = (R / n) ^ (t + 1) := by
      rw [pow_succ]; ring
    simpa only [heq, forwardProduct] using h

private theorem forwardProduct_eq_ofFn {n : ℕ}
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    forwardProduct A t = (List.ofFn fun i : Fin t => A (t - 1 - i)).prod := by
  induction t with
  | zero => simp [forwardProduct]
  | succ t ih =>
    simp only [forwardProduct, List.ofFn_succ, List.prod_cons, Fin.val_zero, Fin.val_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    rw [ih]
    congr 1
    congr 1
    congr 1
    funext i
    congr 1
    omega

private theorem forwardProduct_pos {n : ℕ} {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    {q : ℕ} {R : ℝ} (hX : IsErgodicSet X q R) (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ t, A t ∈ X) : ∀ i j, 0 < forwardProduct A q i j := by
  rw [forwardProduct_eq_ofFn]
  exact hX.primitive _ (fun k => hA _)

private theorem forwardProduct_add {n : ℕ}
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (t k : ℕ) :
    forwardProduct A (t + k) = forwardProduct (fun s => A (t + s)) k * forwardProduct A t := by
  induction k with
  | zero => simp [forwardProduct]
  | succ k ih =>
    rw [Nat.add_succ, forwardProduct, forwardProduct, ih, Matrix.mul_assoc]

private theorem ergodic_row_pos {n : ℕ} {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    {q : ℕ} {R : ℝ} (hX : IsErgodicSet X q R) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ X) (i : Fin n) : ∃ j, 0 < M i j := by
  by_contra h
  push Not at h
  have hz : ∀ j, M i j = 0 := fun j => le_antisymm (h j) (hX.nonneg _ hM i j)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hX.pos_q.ne'
  have hp := forwardProduct_pos hX (fun _ => M) (fun _ => hM) i i
  rw [hk] at hp
  simp only [forwardProduct, Matrix.mul_apply, hz, zero_mul, Finset.sum_const_zero] at hp
  exact lt_irrefl _ hp

private theorem forwardProduct_mulVec_pos {n : ℕ} {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    {q : ℕ} {R : ℝ} (hX : IsErgodicSet X q R) (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ t, A t ∈ X) {w : Fin n → ℝ} (hw : 0 ≤ w) (hw0 : w ≠ 0) :
    ∀ k i, 0 < (forwardProduct A (q + k) *ᵥ w) i := by
  intro k
  induction k with
  | zero => simpa only [Nat.add_zero] using mulVec_pos (forwardProduct_pos hX A hA) hw hw0
  | succ k ih =>
    intro i
    obtain ⟨j, hj⟩ := ergodic_row_pos hX (hA (q + k)) i
    simp only [forwardProduct, ← Matrix.mulVec_mulVec]
    change 0 < ∑ j, A (q + k) i j * (forwardProduct A (q + k) *ᵥ w) j
    exact (Finset.sum_pos_iff_of_nonneg (fun j _ =>
      _root_.mul_nonneg (hX.nonneg _ (hA _) i j) (ih j).le)).2
      ⟨j, Finset.mem_univ _, mul_pos hj (ih j)⟩

private theorem normalize_sub_le {n : ℕ} (hn : 0 < n) {y z : Fin n → ℝ}
    (hy : ∀ i, 0 < y i) (hz : ∀ i, 0 < z i) {a b : ℝ} (ha : 0 < a)
    (hlo : ∀ i, a * z i ≤ y i) (hhi : ∀ i, y i ≤ b * z i) :
    ‖normalize y - normalize z‖ ≤ (b - a) / a := by
  let S := ∑ i, z i
  let T := ∑ i, y i
  have hS : 0 < S := Finset.sum_pos (fun i _ => hz i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hT : 0 < T := Finset.sum_pos (fun i _ => hy i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hlow : a * S ≤ T := by
    simpa only [S, T, Finset.mul_sum] using Finset.sum_le_sum (fun i _ => hlo i)
  have hhigh : T ≤ b * S := by
    simpa only [S, T, Finset.mul_sum] using Finset.sum_le_sum (fun i _ => hhi i)
  have hab : a ≤ b := by nlinarith
  have hD : 0 ≤ b - a := sub_nonneg.2 hab
  apply (pi_norm_le_iff_of_nonneg (div_nonneg hD ha.le)).2
  intro i
  have hiS : z i ≤ S := Finset.single_le_sum (fun j _ => (hz j).le) (Finset.mem_univ i)
  have hid : normalize y i - normalize z i = (y i * S - z i * T) / (T * S) := by
    simp only [normalize, Pi.smul_apply, smul_eq_mul]
    simp_rw [abs_of_pos (hy _), abs_of_pos (hz _)]
    change T⁻¹ * y i - S⁻¹ * z i = _
    field_simp [hS.ne', hT.ne']
  have hnum : |y i * S - z i * T| ≤ (b - a) * z i * S := by
    have h₁ := mul_le_mul_of_nonneg_right (hlo i) hS.le
    have h₂ := mul_le_mul_of_nonneg_right (hhi i) hS.le
    have h₃ := mul_le_mul_of_nonneg_left hlow (hz i).le
    have h₄ := mul_le_mul_of_nonneg_left hhigh (hz i).le
    rw [abs_le]
    constructor <;> nlinarith
  change |normalize y i - normalize z i| ≤ _
  rw [hid, abs_div, abs_of_pos (mul_pos hT hS)]
  apply (div_le_iff₀ (mul_pos hT hS)).2
  calc
    |y i * S - z i * T| ≤ (b - a) * z i * S := hnum
    _ ≤ (b - a) * S * S := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hiS hD) hS.le
    _ ≤ (b - a) / a * (T * S) := by
      have h := mul_le_mul_of_nonneg_left hlow (div_nonneg hD ha.le)
      have h' := mul_le_mul_of_nonneg_right h hS.le
      have he : (b - a) / a * (a * S) * S = (b - a) * S * S := by
        field_simp
      simpa only [he, mul_assoc] using h'

private theorem positive_bounds {n : ℕ} (hn : 0 < n) {y z : Fin n → ℝ}
    (hy : ∀ i, 0 < y i) (hz : ∀ i, 0 < z i) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ (∀ i, a * z i ≤ y i) ∧ (∀ i, y i ≤ b * z i) := by
  classical
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨lo, _, hlo⟩ := Finset.univ.exists_min_image (fun i => y i / z i) hne
  obtain ⟨hi, _, hhi⟩ := Finset.univ.exists_max_image (fun i => y i / z i) hne
  refine ⟨y lo / z lo, y hi / z hi, div_pos (hy lo) (hz lo), hlo hi (Finset.mem_univ _), ?_, ?_⟩
  · intro i
    exact (le_div_iff₀ (hz i)).1 (hlo i (Finset.mem_univ _))
  · intro i
    exact (div_le_iff₀ (hz i)).1 (hhi i (Finset.mem_univ _))

/-- **Weak ergodicity** (López 1961; Cohen 1977, p. 19; Cohen 1982, §3). For any sequence
`A_0, A_1, …` of matrices from an ergodic set and any two nonzero nonnegative initial vectors
`u, v`, the normalized population structures of `A_{t-1} ⋯ A_0 u` and `A_{t-1} ⋯ A_0 v`
converge to each other.

Sources: López (1961), chs. III–IV; Cohen (1977), p. 19; Cohen (1982), §3. -/
public theorem tendsto_normalize_sub (hn : 0 < n) {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    {q : ℕ} {R : ℝ} (hX : IsErgodicSet X q R) (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ t, A t ∈ X) {u v : Fin n → ℝ} (hu : 0 ≤ u) (hu0 : u ≠ 0) (hv : 0 ≤ v)
    (hv0 : v ≠ 0) :
    Tendsto (fun t => ‖normalize (forwardProduct A t *ᵥ u) - normalize (forwardProduct A t *ᵥ v)‖)
      atTop (𝓝 0)
    := by
  let Y := fun t => forwardProduct A (q + t) *ᵥ u
  let Z := fun t => forwardProduct A (q + t) *ᵥ v
  have hY : ∀ t i, 0 < Y t i := forwardProduct_mulVec_pos hX A hA hu hu0
  have hZ : ∀ t i, 0 < Z t i := forwardProduct_mulVec_pos hX A hA hv hv0
  obtain ⟨a, b, ha, _, hlo, hhi⟩ := positive_bounds hn (hY 0) (hZ 0)
  let r : ℝ := (R / n) ^ q
  let c : ℝ := r / (1 + r)
  let K : ℝ := 1 - c
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 < r := pow_pos (div_pos hX.pos_R hn') q
  have hc : 0 < c := div_pos hr (by positivity)
  have hc1 : c < 1 := (div_lt_one (by positivity : (0 : ℝ) < 1 + r)).2 (by linarith)
  have hcr : c ≤ r := (div_le_iff₀ (by positivity : (0 : ℝ) < 1 + r)).2 (by nlinarith)
  have hK : 0 ≤ K := sub_nonneg.2 hc1.le
  have hK1 : K < 1 := by dsimp [K]; linarith
  have hblocks : ∀ k, ∃ a' b' : ℝ, a ≤ a' ∧ b' - a' ≤ K ^ k * (b - a) ∧
      (∀ i, a' * Z (k * q) i ≤ Y (k * q) i) ∧
      (∀ i, Y (k * q) i ≤ b' * Z (k * q) i) := by
    intro k
    induction k with
    | zero => exact ⟨a, b, le_rfl, by simp, by simpa using hlo, by simpa using hhi⟩
    | succ k ih =>
      obtain ⟨a', b', haa, hwidth, hlo', hhi'⟩ := ih
      let B := forwardProduct (fun s => A (q + k * q + s)) q
      have hB : ∀ i j, 0 < B i j := forwardProduct_pos hX _ (fun s => hA _)
      have hBr : ∀ i j l, c * B i l ≤ B i j := by
        intro i j l
        calc
          c * B i l ≤ r * B i l := mul_le_mul_of_nonneg_right hcr (hB i l).le
          _ ≤ B i j := forwardProduct_ratio hn hX _ (fun s => hA _) q i j i l (hB i j)
      obtain ⟨a'', b'', haa', _, hw, hlow, hhigh⟩ :=
        contract_bounds hn hc.le hBr (hZ (k * q)) hlo' hhi'
      have heY : Y ((k + 1) * q) = B *ᵥ Y (k * q) := by
        simp only [Y, Nat.add_mul, Nat.one_mul, Nat.add_assoc, forwardProduct_add,
          ← Matrix.mulVec_mulVec, B]
      have heZ : Z ((k + 1) * q) = B *ᵥ Z (k * q) := by
        simp only [Z, Nat.add_mul, Nat.one_mul, Nat.add_assoc, forwardProduct_add,
          ← Matrix.mulVec_mulVec, B]
      refine ⟨a'', b'', haa.trans haa', ?_, ?_, ?_⟩
      · rw [hw]
        calc
          (1 - c) * (b' - a') ≤ K * (K ^ k * (b - a)) :=
            mul_le_mul_of_nonneg_left hwidth hK
          _ = K ^ (k + 1) * (b - a) := by rw [pow_succ]; ring
      · simpa only [heY, heZ] using hlow
      · simpa only [heY, heZ] using hhigh
  have hbound : ∀ t, ‖normalize (Y t) - normalize (Z t)‖ ≤ K ^ (t / q) * ((b - a) / a) := by
    intro t
    obtain ⟨a', b', haa, hwidth, hlo', hhi'⟩ := hblocks (t / q)
    let B := forwardProduct (fun s => A (q + (t / q) * q + s)) (t % q)
    have hB : ∀ i j, 0 ≤ B i j := forwardProduct_nonneg hX _ (fun s => hA _) _
    have ht : t = (t / q) * q + t % q := by
      have h := Nat.div_add_mod t q
      rw [Nat.mul_comm q] at h
      exact h.symm
    have heY : Y t = B *ᵥ Y ((t / q) * q) := by
      conv_lhs => rw [ht]
      simp only [Y, Nat.add_assoc, forwardProduct_add, ← Matrix.mulVec_mulVec, B]
    have heZ : Z t = B *ᵥ Z ((t / q) * q) := by
      conv_lhs => rw [ht]
      simp only [Z, Nat.add_assoc, forwardProduct_add, ← Matrix.mulVec_mulVec, B]
    obtain ⟨hlow, hhigh⟩ := mulVec_bounds hB hlo' hhi'
    have hlow' : ∀ i, a' * Z t i ≤ Y t i := by simpa only [heY, heZ] using hlow
    have hhigh' : ∀ i, Y t i ≤ b' * Z t i := by simpa only [heY, heZ] using hhigh
    have ha' : 0 < a' := ha.trans_le haa
    have hab' : a' ≤ b' := by
      have h₁ := hlow' ⟨0, hn⟩
      have h₂ := hhigh' ⟨0, hn⟩
      nlinarith [hZ t ⟨0, hn⟩]
    calc
      ‖normalize (Y t) - normalize (Z t)‖ ≤ (b' - a') / a' :=
        normalize_sub_le hn (hY t) (hZ t) ha' hlow' hhigh'
      _ ≤ (b' - a') / a := div_le_div_of_nonneg_left (sub_nonneg.2 hab') ha haa
      _ ≤ (K ^ (t / q) * (b - a)) / a := div_le_div_of_nonneg_right hwidth ha.le
      _ = K ^ (t / q) * ((b - a) / a) := by ring
  have hdiv : Tendsto (fun t => (t - q) / q) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    exact eventually_atTop.2 ⟨k * q + q, fun t ht =>
      (Nat.le_div_iff_mul_le hX.pos_q).2 (by omega)⟩
  have hlim : Tendsto (fun t => K ^ ((t - q) / q) * ((b - a) / a)) atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_def] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hK hK1).comp hdiv).mul_const ((b - a) / a)
  apply squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) _ hlim
  refine eventually_atTop.2 ⟨q, fun t ht => ?_⟩
  have he : q + (t - q) = t := by omega
  simpa only [Y, Z, he] using hbound (t - q)

end WantedExt.Biology.Ecology.WeakErgodicityWanted
