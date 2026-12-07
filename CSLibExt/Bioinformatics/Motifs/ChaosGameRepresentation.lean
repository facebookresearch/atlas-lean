/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Suffix cells of the chaos game representation

Words are in chronological order. When every seed coordinate lies in `[0, 1)`, the last letter
supplies the leading binary digit of each forward coordinate, and the first letter supplies it
for each backward coordinate. Seeds in `[0, 1]` still guarantee closed dyadic cell membership,
but a point on an upper face need not have the cell's leading digits. A cut counts letters
already read, so the point of the empty word is its seed.

References: J. S. Almeida and S. Vinga, *Computing distribution of scale independent motifs in
biological sequences* (2006), Results, Equation 1, <https://doi.org/10.1186/1748-7188-1-18>;
H. J. Jeffrey, *Chaos game representation of gene structure*,
<https://doi.org/10.1093/nar/18.8.2163>.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Motifs.ChaosGameRepresentation

variable {α : Type*} {D n k : ℕ}

local notation "q" => (2 : ℝ)⁻¹

/-- The coordinate of a Boolean vertex, either zero or one. -/
def bitReal (b : Bool) : ℝ := if b then 1 else 0

/-- The forward point after reading a word from left to right, starting at `x`. -/
noncomputable def forwardCoord (U : α → Fin D → Bool) (x : Fin D → ℝ) :
    {n : ℕ} → (Fin n → α) → Fin D → ℝ
  | 0, _ => x
  | n + 1, s => fun j => q * forwardCoord U x (Fin.init s) j + q * bitReal (U (s (Fin.last n)) j)

/-- The backward point at the start of a word, with right endpoint seed `y`. -/
noncomputable def backwardCoord (U : α → Fin D → Bool) (y : Fin D → ℝ) :
    {n : ℕ} → (Fin n → α) → Fin D → ℝ
  | 0, _ => y
  | _ + 1, s => fun j => q * backwardCoord U y (Fin.tail s) j + q * bitReal (U (s 0) j)

/-- Reading backwards agrees exactly with reading the reversed word forwards. -/
theorem backwardCoord_eq_reverse (U : α → Fin D → Bool) (y : Fin D → ℝ) (s : Fin n → α) :
    backwardCoord U y s = forwardCoord U y (fun i => s i.rev) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext j
    simp only [backwardCoord, forwardCoord, Fin.rev_last, ih (Fin.tail s)]
    have h : Fin.init (fun i => s i.rev) = (fun i => Fin.tail s i.rev) := by
      funext i
      exact congrArg s (Fin.rev_castSucc i)
    rw [h]

/-- The lower corner of a dyadic word cell: the last letter has weight one half. -/
noncomputable def cellLower (U : α → Fin D → Bool) (s : Fin k → α) (j : Fin D) : ℝ :=
  ∑ r : Fin k, q ^ (r.val + 1) * bitReal (U (s r.rev) j)

private theorem cellLower_succ (U : α → Fin D → Bool) (s : Fin (k + 1) → α) (j : Fin D) :
    cellLower U s j = q * cellLower U (Fin.init s) j + q * bitReal (U (s (Fin.last k)) j) := by
  rw [cellLower, Fin.sum_univ_succ, cellLower, Finset.mul_sum]
  simp only [Fin.val_zero, zero_add, pow_one, Fin.rev_zero, Fin.val_succ, Fin.rev_succ, Fin.init]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

/-- The forward coordinate is the weighted sum of the reversed letters plus the attenuated seed. -/
theorem forwardCoord_unroll (U : α → Fin D → Bool) (x : Fin D → ℝ) (s : Fin n → α) (j : Fin D) :
    forwardCoord U x s j = cellLower U s j + q ^ n * x j := by
  induction n with
  | zero => simp [forwardCoord, cellLower]
  | succ n ih =>
    simp only [forwardCoord, ih, cellLower_succ, pow_succ]
    ring

/-- In the backward sum the letters occur in chronological order, starting with weight one half. -/
theorem backwardCoord_unroll (U : α → Fin D → Bool) (y : Fin D → ℝ) (s : Fin n → α) (j : Fin D) :
    backwardCoord U y s j =
      (∑ r : Fin n, q ^ (r.val + 1) * bitReal (U (s r) j)) + q ^ n * y j := by
  simp only [backwardCoord_eq_reverse, forwardCoord_unroll, cellLower, Fin.rev_rev]

/-- The integer bin index in one coordinate. The earliest letter supplies bit zero. -/
def cellIndex (U : α → Fin D → Bool) (w : Fin k → α) (j : Fin D) : ℕ :=
  Nat.ofBits fun i => U (w i) j

private theorem ofBits_sum {m : ℕ} (f : Fin m → Bool) :
    Nat.ofBits f = ∑ i : Fin m, 2 ^ i.val * (f i).toNat := by
  induction m with
  | zero => simp [Nat.ofBits_zero]
  | succ m ih =>
    rw [Nat.ofBits_succ, ih, Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, one_mul, Function.comp_apply, Fin.val_succ, pow_succ]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- The integer index is the sum of the place values of the last `k` letters, newest first. -/
theorem cellIndex_eq_sum (U : α → Fin D → Bool) (w : Fin k → α) (j : Fin D) :
    cellIndex U w j = ∑ r : Fin k, 2 ^ r.rev.val * (if U (w r.rev) j then 1 else 0) := by
  rw [cellIndex, ofBits_sum, ← Equiv.sum_comp Fin.revPerm
    (fun i : Fin k => 2 ^ i.val * (U (w i) j).toNat)]
  apply Finset.sum_congr rfl
  intro i _
  change 2 ^ i.rev.val * (U (w i.rev) j).toNat = _
  cases U (w i.rev) j <;> rfl

/-- Multiplying a cell corner by the number of bins gives its exact integer index. -/
theorem scale_cellLower (U : α → Fin D → Bool) (w : Fin k → α) (j : Fin D) :
    (2 : ℝ) ^ k * cellLower U w j = cellIndex U w j := by
  rw [cellIndex_eq_sum, cellLower, Finset.mul_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro r _
  have h : (2 : ℝ) ^ k * q ^ (r.val + 1) = 2 ^ r.rev.val := by
    rw [Fin.val_rev, pow_sub₀ _ (by norm_num) (by omega), inv_pow]
  rw [← mul_assoc, h]
  cases U (w r.rev) j <;> simp [bitReal]

private theorem scale_width (k : ℕ) : (2 : ℝ) ^ k * q ^ k = 1 := by
  rw [inv_pow, mul_inv_cancel₀ (by positivity)]

private theorem scale_forward (U : α → Fin D → Bool) (x : Fin D → ℝ) (w : Fin k → α)
    (j : Fin D) : (2 : ℝ) ^ k * forwardCoord U x w j = cellIndex U w j + x j := by
  rw [forwardCoord_unroll, mul_add, scale_cellLower, ← mul_assoc, scale_width, one_mul]

/-- The closed unit cube is invariant under forward iteration. -/
theorem forwardCoord_mem_Icc (U : α → Fin D → Bool) {x : Fin D → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc 0 1) (s : Fin n → α) (j : Fin D) :
    forwardCoord U x s j ∈ Set.Icc 0 1 := by
  have h := scale_forward U x s j
  have hbin : (cellIndex U s j : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.ofBits_lt_two_pow (fun i => U (s i) j)))
  have hpos : 0 < (2 : ℝ) ^ n := by positivity
  constructor
  · apply nonneg_of_mul_nonneg_right _ hpos
    rw [h]
    exact add_nonneg (Nat.cast_nonneg _) (hx j).1
  · apply le_of_mul_le_mul_left (a := (2 : ℝ) ^ n) _ hpos
    rw [h, mul_one]
    linarith [(hx j).2]

/-- A seed in the half-open unit cube `[0, 1)^D` stays in `[0, 1)^D` under forward iteration. -/
theorem forwardCoord_mem_Ico (U : α → Fin D → Bool) {x : Fin D → ℝ}
    (hx : ∀ j, x j ∈ Set.Ico 0 1) (s : Fin n → α) (j : Fin D) :
    forwardCoord U x s j ∈ Set.Ico 0 1 := by
  have hbin : (cellIndex U s j : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.ofBits_lt_two_pow (fun i => U (s i) j)))
  refine ⟨(forwardCoord_mem_Icc U (fun l => ⟨(hx l).1, (hx l).2.le⟩) s j).1, ?_⟩
  apply lt_of_mul_lt_mul_left (a := (2 : ℝ) ^ n) _ (by positivity)
  rw [scale_forward, mul_one]
  linarith [(hx j).2]

/-- Backward iteration preserves the closed unit cube. -/
theorem backwardCoord_mem_Icc (U : α → Fin D → Bool) {y : Fin D → ℝ}
    (hy : ∀ j, y j ∈ Set.Icc 0 1) (s : Fin n → α) (j : Fin D) :
    backwardCoord U y s j ∈ Set.Icc 0 1 := by
  rw [backwardCoord_eq_reverse]
  exact forwardCoord_mem_Icc U hy _ j

/-- Backward iteration preserves the half-open unit cube. -/
theorem backwardCoord_mem_Ico (U : α → Fin D → Bool) {y : Fin D → ℝ}
    (hy : ∀ j, y j ∈ Set.Ico 0 1) (s : Fin n → α) (j : Fin D) :
    backwardCoord U y s j ∈ Set.Ico 0 1 := by
  rw [backwardCoord_eq_reverse]
  exact forwardCoord_mem_Ico U hy _ j

/-- The forward point at cut `i`, after precisely the first `i` letters. -/
noncomputable def forwardAt (U : α → Fin D → Bool) (x : Fin D → ℝ) (s : Fin n → α)
    (i : ℕ) (h : i ≤ n) : Fin D → ℝ := forwardCoord U x (s ∘ Fin.castLE h)

/-- The backward point at cut `i`, using the letters at offsets `i` through `n - 1`. -/
noncomputable def backwardAt (U : α → Fin D → Bool) (y : Fin D → ℝ) (s : Fin n → α)
    (i : ℕ) (h : i ≤ n) : Fin D → ℝ :=
  backwardCoord U y (s ∘ Fin.castLE (Nat.add_sub_of_le h).le ∘ Fin.natAdd i)

/-- No letter precedes the initial cut, so its forward point is the seed. -/
@[simp] theorem forwardAt_zero (U : α → Fin D → Bool) (x : Fin D → ℝ) (s : Fin n → α) :
    forwardAt U x s 0 (Nat.zero_le _) = x := rfl

/-- No letter follows the final cut, so its backward point is the seed. -/
@[simp] theorem backwardAt_end (U : α → Fin D → Bool) (y : Fin D → ℝ) (s : Fin n → α) :
    backwardAt U y s n le_rfl = y := by
  have empty {m : ℕ} (hm : m = 0) (w : Fin m → α) : backwardCoord U y w = y := by
    subst m
    rfl
  exact empty (Nat.sub_self n) _

/-- Reversal exchanges a backward cut `i` with the forward cut `n - i` in the reversed word. -/
theorem backwardAt_eq_reverse (U : α → Fin D → Bool) (y : Fin D → ℝ) (s : Fin n → α)
    (i : ℕ) (hi : i ≤ n) : backwardAt U y s i hi =
      forwardAt U y (fun r => s r.rev) (n - i) (by omega) := by
  rw [backwardAt, backwardCoord_eq_reverse, forwardAt]
  congr 1
  funext r
  apply congrArg s
  apply Fin.ext
  change i + r.rev.val = n - (r.val + 1)
  rw [Fin.val_rev]
  omega

/-- Advancing a forward cut by one averages the old point with the next vertex. -/
theorem forwardAt_succ (U : α → Fin D → Bool) (x : Fin D → ℝ) (s : Fin n → α) (i : Fin n)
    (j : Fin D) : forwardAt U x s (i.val + 1) i.isLt j =
      q * forwardAt U x s i.val i.isLt.le j + q * bitReal (U (s i) j) := rfl

private theorem backward_slice_step (U : α → Fin D → Bool) (y : Fin D → ℝ) (s : Fin n → α)
    (a m : ℕ) (h : a + (m + 1) ≤ n) (j : Fin D) :
    backwardCoord U y (s ∘ Fin.castLE h ∘ Fin.natAdd a) j =
      q * backwardCoord U y
        (s ∘ Fin.castLE (show a + 1 + m ≤ n by omega) ∘ Fin.natAdd (a + 1)) j +
        q * bitReal (U (s ⟨a, by omega⟩) j) := by
  have ht : Fin.tail (s ∘ Fin.castLE h ∘ Fin.natAdd a) =
      s ∘ Fin.castLE (show a + 1 + m ≤ n by omega) ∘ Fin.natAdd (a + 1) := by
    funext r
    apply congrArg s
    exact Fin.ext (by change a + (r.val + 1) = a + 1 + r.val; omega)
  simp only [backwardCoord, ht, Function.comp_apply]
  rfl

/-- Moving a backward cut one letter to the left averages the next point with that letter. -/
theorem backwardAt_step (U : α → Fin D → Bool) (y : Fin D → ℝ) (s : Fin n → α) (i : Fin n)
    (j : Fin D) : backwardAt U y s i.val i.isLt.le j =
      q * backwardAt U y s (i.val + 1) i.isLt j + q * bitReal (U (s i) j) := by
  unfold backwardAt
  have h := backward_slice_step U y s i.val (n - (i.val + 1)) (by omega) j
  have e : n - i.val = (n - (i.val + 1)) + 1 := by omega
  have hw {l m : ℕ} (el : l = m) (hl : i.val + l ≤ n) (hm : i.val + m ≤ n) :
      backwardCoord U y (s ∘ Fin.castLE hl ∘ Fin.natAdd i.val) =
        backwardCoord U y (s ∘ Fin.castLE hm ∘ Fin.natAdd i.val) := by
    subst m
    rfl
  exact (congrFun (hw e (by omega) (by omega)) j).trans h

/-- Splitting at any cut leaves the forward recurrence on the following window with the cut seed. -/
theorem forwardAt_window (U : α → Fin D → Bool) (x : Fin D → ℝ) (s : Fin n → α)
    (a k : ℕ) (h : a + k ≤ n) : forwardAt U x s (a + k) h =
      forwardCoord U (forwardAt U x s a (by omega)) (s ∘ Fin.castLE h ∘ Fin.natAdd a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext j
    exact (forwardAt_succ U x s ⟨a + k, by omega⟩ j).trans (by
      change q * forwardAt U x s (a + k) _ j + _ = _
      rw [ih (by omega)]
      rfl)

/-- The corresponding backward split reads a window from its right endpoint to its left. -/
theorem backwardAt_window (U : α → Fin D → Bool) (y : Fin D → ℝ) (s : Fin n → α)
    (a k : ℕ) (h : a + k ≤ n) : backwardAt U y s a (by omega) =
      backwardCoord U (backwardAt U y s (a + k) h) (s ∘ Fin.castLE h ∘ Fin.natAdd a) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    funext j
    rw [backwardAt_step U y s ⟨a, by omega⟩ j, backward_slice_step]
    have he : a + 1 + k = a + (k + 1) := by omega
    have hs : backwardAt U y s (a + 1 + k) (by omega) = backwardAt U y s (a + (k + 1)) h :=
      congrArg (fun c : Fin (n + 1) => backwardAt U y s c.val (by omega))
        (Fin.ext he : (⟨a + 1 + k, by omega⟩ : Fin (n + 1)) = ⟨a + (k + 1), by omega⟩)
    rw [ih (a + 1) (by omega), hs]

private theorem affine_mirror {a b t : ℝ} (ht : 0 ≤ t) (hlt : t < 1)
    (ha : 0 ≤ a) (ha' : a + t ≤ 1) (hb : 0 ≤ b) (hb' : b + t ≤ 1) :
    ∃! z : ℝ × ℝ, z.1 ∈ Set.Icc 0 1 ∧ z.2 ∈ Set.Icc 0 1 ∧
      z.1 = b + t * z.2 ∧ z.2 = a + t * z.1 := by
  have hd : 0 < 1 - t * t := by nlinarith [mul_pos (sub_pos.mpr hlt) (by linarith : 0 < 1 + t)]
  let x := (b + t * a) / (1 - t * t)
  have hx : 0 ≤ x := div_nonneg (by positivity) hd.le
  have hx' : x ≤ 1 := by
    apply (div_le_iff₀ hd).2
    nlinarith [mul_le_mul_of_nonneg_left ha' ht]
  have he : x * (1 - t * t) = b + t * a := (eq_div_iff hd.ne').1 rfl
  refine ⟨(x, a + t * x), ⟨⟨hx, hx'⟩, ⟨by positivity, ?_⟩, ?_, rfl⟩, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hx' ht]
  · linarith only [he]
  · rintro ⟨u, v⟩ ⟨_, _, hu, hv⟩
    change u = b + t * v at hu
    change v = a + t * u at hv
    have hux : u = x := by
      apply (eq_div_iff hd.ne').2
      rw [hv] at hu
      linarith only [hu]
    exact Prod.ext hux (by simpa only [hux] using hv)

/-- For a word of length at least two, there is exactly one pair of seeds in `[0, 1]^D` such
that the left seed equals the backward point at cut one and the right seed equals the penultimate
forward point. The cube is closed rather than half-open: for example, if every letter of the word
maps to the all-ones vertex, the all-ones pair satisfies both mirror equations. -/
theorem existsUnique_mirrorSeeds (U : α → Fin D → Bool) (s : Fin n → α) (hn : 2 ≤ n) :
    ∃! z : (Fin D → ℝ) × (Fin D → ℝ),
      (∀ j, z.1 j ∈ Set.Icc 0 1) ∧ (∀ j, z.2 j ∈ Set.Icc 0 1) ∧
        z.1 = backwardAt U z.2 s 1 (by omega) ∧ z.2 = forwardAt U z.1 s (n - 1) (by omega) := by
  let t := q ^ (n - 1)
  let a := forwardAt U (fun _ => 0) s (n - 1) (by omega)
  let b := backwardAt U (fun _ => 0) s 1 (by omega)
  have hf (x : Fin D → ℝ) (j : Fin D) : forwardAt U x s (n - 1) (by omega) j =
      a j + t * x j := by simp [forwardAt, forwardCoord_unroll, a, t]
  have hb (y : Fin D → ℝ) (j : Fin D) : backwardAt U y s 1 (by omega) j =
      b j + t * y j := by simp [backwardAt, backwardCoord_unroll, b, t]
  have unique (j : Fin D) := affine_mirror (a := a j) (b := b j) (t := t)
    (by dsimp [t]; positivity) (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
    (forwardCoord_mem_Icc U (fun _ => ⟨le_rfl, zero_le_one⟩) _ j).1
    (by have hh : forwardAt U (fun _ => 1) s (n - 1) (by omega) j ≤ 1 :=
          (forwardCoord_mem_Icc U (fun _ => ⟨zero_le_one, le_rfl⟩) _ j).2
        simpa only [hf, mul_one] using hh)
    (backwardCoord_mem_Icc U (fun _ => ⟨le_rfl, zero_le_one⟩) _ j).1
    (by have hh : backwardAt U (fun _ => 1) s 1 (by omega) j ≤ 1 :=
          (backwardCoord_mem_Icc U (fun _ => ⟨zero_le_one, le_rfl⟩) _ j).2
        simpa only [hb, mul_one] using hh)
  choose z hz using fun j => (unique j).exists
  let x := fun j => (z j).1
  let y := fun j => (z j).2
  refine ⟨(x, y), ⟨fun j => (hz j).1, fun j => (hz j).2.1, ?_, ?_⟩, ?_⟩
  · funext j
    exact (hz j).2.2.1.trans (hb y j).symm
  · funext j
    exact (hz j).2.2.2.trans (hf x j).symm
  · rintro ⟨u, v⟩ ⟨hu, hv, hbu, hfv⟩
    have he (j : Fin D) : (u j, v j) = z j := by
      apply (unique j).unique _ (hz j)
      exact ⟨hu j, hv j, (congrFun hbu j).trans (hb v j), (congrFun hfv j).trans (hf u j)⟩
    exact Prod.ext (funext fun j => congrArg Prod.fst (he j))
      (funext fun j => congrArg Prod.snd (he j))

/-- The closed dyadic subcube indexed by a word of length `k`. -/
def cellClosed (U : α → Fin D → Bool) (w : Fin k → α) : Set (Fin D → ℝ) :=
  {p | ∀ j, p j ∈ Set.Icc (cellLower U w j) (cellLower U w j + q ^ k)}

/-- The dyadic subcube with its upper face omitted in every coordinate. -/
def cellHalfOpen (U : α → Fin D → Bool) (w : Fin k → α) : Set (Fin D → ℝ) :=
  {p | ∀ j, p j ∈ Set.Ico (cellLower U w j) (cellLower U w j + q ^ k)}

private theorem word_closed (U : α → Fin D → Bool) {x : Fin D → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc 0 1) (w : Fin k → α) : forwardCoord U x w ∈ cellClosed U w := by
  intro j
  rw [forwardCoord_unroll]
  exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) (hx j).1),
    add_le_add_right (mul_le_of_le_one_right (by positivity) (hx j).2) _⟩

private theorem word_halfOpen (U : α → Fin D → Bool) {x : Fin D → ℝ}
    (hx : ∀ j, x j ∈ Set.Ico 0 1) (w : Fin k → α) : forwardCoord U x w ∈ cellHalfOpen U w := by
  intro j
  rw [forwardCoord_unroll]
  exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) (hx j).1),
    add_lt_add_right (mul_lt_of_lt_one_right (by positivity) (hx j).2) _⟩

/-- For a seed in the closed unit cube `[0, 1]^D`, the forward point at the end of a length-`k`
window lies in that window's closed dyadic cell. -/
theorem forwardAt_mem_closed (U : α → Fin D → Bool) {x : Fin D → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc 0 1) (s : Fin n → α) (a k : ℕ) (h : a + k ≤ n) :
    forwardAt U x s (a + k) h ∈ cellClosed U (s ∘ Fin.castLE h ∘ Fin.natAdd a) := by
  rw [forwardAt_window]
  exact word_closed U (forwardCoord_mem_Icc U hx _) _

/-- For a seed in the half-open unit cube `[0, 1)^D`, the forward point at the end of a
length-`k` window lies in that window's half-open dyadic cell. -/
theorem forwardAt_mem_halfOpen (U : α → Fin D → Bool) {x : Fin D → ℝ}
    (hx : ∀ j, x j ∈ Set.Ico 0 1) (s : Fin n → α) (a k : ℕ) (h : a + k ≤ n) :
    forwardAt U x s (a + k) h ∈ cellHalfOpen U (s ∘ Fin.castLE h ∘ Fin.natAdd a) := by
  rw [forwardAt_window]
  exact word_halfOpen U (forwardCoord_mem_Ico U hx _) _

/-- For a seed in the closed unit cube `[0, 1]^D`, the backward point at a window's start lies
in the closed dyadic cell of the reversed window. -/
theorem backwardAt_mem_closed (U : α → Fin D → Bool) {y : Fin D → ℝ}
    (hy : ∀ j, y j ∈ Set.Icc 0 1) (s : Fin n → α) (a k : ℕ) (h : a + k ≤ n) :
    backwardAt U y s a (by omega) ∈
      cellClosed U ((s ∘ Fin.castLE h ∘ Fin.natAdd a) ∘ Fin.rev) := by
  rw [backwardAt_window U y s a k h, backwardCoord_eq_reverse]
  exact word_closed U (backwardCoord_mem_Icc U hy _) _

/-- For a seed in the half-open unit cube `[0, 1)^D`, the backward point at a window's start
lies in the half-open dyadic cell of the reversed window. -/
theorem backwardAt_mem_halfOpen (U : α → Fin D → Bool) {y : Fin D → ℝ}
    (hy : ∀ j, y j ∈ Set.Ico 0 1) (s : Fin n → α) (a k : ℕ) (h : a + k ≤ n) :
    backwardAt U y s a (by omega) ∈
      cellHalfOpen U ((s ∘ Fin.castLE h ∘ Fin.natAdd a) ∘ Fin.rev) := by
  rw [backwardAt_window U y s a k h, backwardCoord_eq_reverse]
  exact word_halfOpen U (backwardCoord_mem_Ico U hy _) _

private theorem scaled_mem_iff (U : α → Fin D → Bool) (w : Fin k → α) (p : Fin D → ℝ)
    (j : Fin D) : p j ∈ Set.Ico (cellLower U w j) (cellLower U w j + q ^ k) ↔
      (cellIndex U w j : ℝ) ≤ 2 ^ k * p j ∧ (2 : ℝ) ^ k * p j < cellIndex U w j + 1 := by
  have hp : 0 < (2 : ℝ) ^ k := by positivity
  rw [Set.mem_Ico, ← mul_le_mul_iff_right₀ hp, ← mul_lt_mul_iff_right₀ hp, mul_add,
    scale_cellLower, scale_width]

private theorem floor_of_mem (U : α → Fin D → Bool) {w : Fin k → α} {p : Fin D → ℝ}
    (hp : p ∈ cellHalfOpen U w) (j : Fin D) : ⌊(2 : ℝ) ^ k * p j⌋₊ = cellIndex U w j := by
  have hh := (scaled_mem_iff U w p j).1 (hp j)
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hh.1)).2 hh

/-- For a seed in the half-open unit cube `[0, 1)^D`, the scaled floor `⌊2^k * u⌋` of a forward
coordinate at the end of a length-`k` window equals the integer represented by that coordinate's
vertex bits, newest first. -/
theorem forwardAt_floor (U : α → Fin D → Bool) {x : Fin D → ℝ} (hx : ∀ j, x j ∈ Set.Ico 0 1)
    (s : Fin n → α) (a k : ℕ) (h : a + k ≤ n) (j : Fin D) :
    ⌊(2 : ℝ) ^ k * forwardAt U x s (a + k) h j⌋ =
      ↑(∑ r : Fin k, 2 ^ r.rev.val *
        (if U (s ((Fin.natAdd a r.rev).castLE h)) j then 1 else 0) : ℕ) := by
  have hsum := cellIndex_eq_sum U (s ∘ Fin.castLE h ∘ Fin.natAdd a) j
  simp only [Function.comp_apply] at hsum
  rw [← hsum, ← floor_of_mem U (forwardAt_mem_halfOpen U hx s a k h) j]
  exact (Int.natCast_floor_eq_floor (mul_nonneg (by positivity)
    (forwardCoord_mem_Ico U hx _ j).1)).symm

/-- For a seed in the half-open unit cube `[0, 1)^D`, bit `k - 1 - r` of the scaled floor
`⌊2^k * u⌋₊` of a forward coordinate at the end of a length-`k` window is the vertex bit from
`r` letters ago. -/
theorem forwardAt_testBit (U : α → Fin D → Bool) {x : Fin D → ℝ} (hx : ∀ j, x j ∈ Set.Ico 0 1)
    (s : Fin n → α) (a k : ℕ) (h : a + k ≤ n) (j : Fin D) (r : Fin k) :
    (⌊(2 : ℝ) ^ k * forwardAt U x s (a + k) h j⌋₊).testBit r.rev.val =
      U (s ((Fin.natAdd a r.rev).castLE h)) j := by
  rw [floor_of_mem U (forwardAt_mem_halfOpen U hx s a k h) j]
  exact Nat.testBit_ofBits_lt _ _ r.rev.isLt

private theorem distances_of_cell (U : α → Fin D → Bool) {w : Fin k → α} {p v : Fin D → ℝ}
    (hp : p ∈ cellClosed U w) (hv : v ∈ cellClosed U w) :
    (∀ j, |p j - v j| ≤ q ^ k) ∧ √(∑ j, (p j - v j) ^ 2) ≤ q ^ k * √(D : ℝ) := by
  have hc (j : Fin D) : |p j - v j| ≤ q ^ k := by
    rw [abs_le]
    constructor <;> linarith [(hp j).1, (hp j).2, (hv j).1, (hv j).2]
  refine ⟨hc, ?_⟩
  calc
    √(∑ j, (p j - v j) ^ 2) ≤ √(∑ _ : Fin D, (q ^ k) ^ 2) := by
      apply Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 (hc j)
    _ = q ^ k * √(D : ℝ) := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [mul_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- For seeds in the closed unit cube `[0, 1]^D`, equal preceding windows of length `k` put the
forward endpoints within `2⁻ᵏ` in each coordinate and within `2⁻ᵏ √D` in Euclidean distance. -/
theorem forwardAt_dist_of_window_eq {m : ℕ} (U : α → Fin D → Bool) {x y : Fin D → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc 0 1) (hy : ∀ j, y j ∈ Set.Icc 0 1) (s : Fin n → α) (v : Fin m → α)
    (a b k : ℕ) (ha : a + k ≤ n) (hb : b + k ≤ m)
    (hw : s ∘ Fin.castLE ha ∘ Fin.natAdd a = v ∘ Fin.castLE hb ∘ Fin.natAdd b) :
    (∀ j, |forwardAt U x s (a + k) ha j - forwardAt U y v (b + k) hb j| ≤ q ^ k) ∧
      √(∑ j, (forwardAt U x s (a + k) ha j - forwardAt U y v (b + k) hb j) ^ 2) ≤
        q ^ k * √(D : ℝ) := by
  exact distances_of_cell U (hw ▸ forwardAt_mem_closed U hx s a k ha)
    (forwardAt_mem_closed U hy v b k hb)

/-- For seeds in the closed unit cube `[0, 1]^D`, equal following windows of length `k` put the
backward start points within `2⁻ᵏ` in each coordinate and within `2⁻ᵏ √D` in Euclidean distance. -/
theorem backwardAt_dist_of_window_eq {m : ℕ} (U : α → Fin D → Bool) {x y : Fin D → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc 0 1) (hy : ∀ j, y j ∈ Set.Icc 0 1) (s : Fin n → α) (v : Fin m → α)
    (a b k : ℕ) (ha : a + k ≤ n) (hb : b + k ≤ m)
    (hw : s ∘ Fin.castLE ha ∘ Fin.natAdd a = v ∘ Fin.castLE hb ∘ Fin.natAdd b) :
    (∀ j, |backwardAt U x s a (by omega) j - backwardAt U y v b (by omega) j| ≤ q ^ k) ∧
      √(∑ j, (backwardAt U x s a (by omega) j - backwardAt U y v b (by omega) j) ^ 2) ≤
        q ^ k * √(D : ℝ) := by
  exact distances_of_cell U (hw ▸ backwardAt_mem_closed U hx s a k ha)
    (backwardAt_mem_closed U hy v b k hb)

private theorem eq_of_common_cell {U : α → Fin D → Bool} (hU : Function.Injective U)
    {u v : Fin k → α} {p : Fin D → ℝ} (hu : p ∈ cellHalfOpen U u) (hv : p ∈ cellHalfOpen U v) :
    u = v := by
  funext i
  apply hU
  funext j
  have he := (floor_of_mem U hu j).symm.trans (floor_of_mem U hv j)
  exact (Nat.testBit_ofBits_lt _ _ i.isLt).symm.trans
    ((congrArg (fun m : ℕ => m.testBit i.val) he).trans (Nat.testBit_ofBits_lt _ _ i.isLt))

/-- Distinct words of the same length index disjoint half-open cells for any injective code. -/
theorem cellHalfOpen_pairwiseDisjoint {U : α → Fin D → Bool} (hU : Function.Injective U) (k : ℕ) :
    Pairwise (fun u v : Fin k → α => Disjoint (cellHalfOpen U u) (cellHalfOpen U v)) := by
  intro u v huv
  exact Set.disjoint_left.mpr fun _ hu hv => huv (eq_of_common_cell hU hu hv)

/-- The half-open cells cover exactly the half-open unit cube for a surjective vertex code. -/
theorem iUnion_cellHalfOpen {U : α → Fin D → Bool} (hU : Function.Surjective U) (k : ℕ) :
    (⋃ w : Fin k → α, cellHalfOpen U w) = {p | ∀ j, p j ∈ Set.Ico 0 1} := by
  ext p
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨w, hw⟩ j
    have hh := (scaled_mem_iff U w p j).1 (hw j)
    have hb : (cellIndex U w j : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (Nat.succ_le_of_lt (Nat.ofBits_lt_two_pow (fun i => U (w i) j)))
    constructor
    · exact nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans hh.1) (by positivity)
    · exact lt_of_mul_lt_mul_left (a := (2 : ℝ) ^ k)
        (by simpa using hh.2.trans_le hb) (by positivity)
  · intro hp
    let b (j : Fin D) := ⌊(2 : ℝ) ^ k * p j⌋₊
    have hpos : 0 < (2 : ℝ) ^ k := by positivity
    have hb (j : Fin D) : b j < 2 ^ k := by
      apply (Nat.floor_lt (mul_nonneg hpos.le (hp j).1)).2
      simpa using (mul_lt_mul_of_pos_left (hp j).2 hpos)
    choose w hw using fun i : Fin k => hU (fun j => (b j).testBit i)
    refine ⟨w, fun j => (scaled_mem_iff U w p j).2 ?_⟩
    have he : cellIndex U w j = b j := by
      simp only [cellIndex, hw, Nat.ofBits_testBit, Nat.mod_eq_of_lt (hb j)]
    rw [he]
    exact ⟨Nat.floor_le (mul_nonneg hpos.le (hp j).1), Nat.lt_floor_add_one _⟩

/-- For an injective vertex code `U` and a seed in the half-open unit cube `[0, 1)^D`, the
forward point at the end of a length-`k` window lies in `cellHalfOpen U w` if and only if the
window equals `w`. -/
theorem forwardAt_mem_iff_window_eq {U : α → Fin D → Bool} (hU : Function.Injective U)
    {x : Fin D → ℝ} (hx : ∀ j, x j ∈ Set.Ico 0 1) (s : Fin n → α) (a k : ℕ) (h : a + k ≤ n)
    (w : Fin k → α) : forwardAt U x s (a + k) h ∈ cellHalfOpen U w ↔
      s ∘ Fin.castLE h ∘ Fin.natAdd a = w := by
  have hm := forwardAt_mem_halfOpen U hx s a k h
  exact ⟨fun hw => eq_of_common_cell hU hm hw, fun he => he ▸ hm⟩

open scoped Classical in
/-- For an injective vertex code `U`, a seed in the half-open unit cube `[0, 1)^D`, and a word
`w` of length `k ≤ n`, the number of visits to `cellHalfOpen U w` at complete-window cuts `k`
through `n` equals the number of overlapping occurrences of `w` in `s`. -/
theorem cellVisits_eq_factorCount {U : α → Fin D → Bool} (hU : Function.Injective U)
    {x : Fin D → ℝ} (hx : ∀ j, x j ∈ Set.Ico 0 1) (s : Fin n → α) (w : Fin k → α) (hk : k ≤ n) :
    (Finset.univ.filter (fun a : Fin (n - k + 1) =>
      forwardAt U x s (a.val + k) (by omega) ∈ cellHalfOpen U w)).card =
    (Finset.univ.filter (fun a : Fin (n - k + 1) =>
      s ∘ Fin.castLE (show a.val + k ≤ n by omega) ∘ Fin.natAdd a.val = w)).card := by
  classical
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact forwardAt_mem_iff_window_eq hU hx s a.val k _ w

/-- The dyadic coordinate sum at cut `i` uses the first `i` letters, in reverse order. -/
theorem forwardAt_unroll (U : α → Fin D → Bool) (x : Fin D → ℝ) (s : Fin n → α)
    (i : ℕ) (hi : i ≤ n) (j : Fin D) : forwardAt U x s i hi j =
      (∑ r : Fin i, q ^ (r.val + 1) * bitReal (U (s ⟨i - 1 - r.val, by omega⟩) j)) +
        q ^ i * x j := by
  rw [forwardAt, forwardCoord_unroll, cellLower]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  have e : (r.rev.castLE hi : Fin n) = ⟨i - 1 - r.val, by omega⟩ := by
    apply Fin.ext
    change r.rev.val = i - 1 - r.val
    rw [Fin.val_rev]
    omega
  rw [Function.comp_apply, e]

/-- The dyadic coordinate sum at a backward cut starts with the letter at that offset. -/
theorem backwardAt_unroll (U : α → Fin D → Bool) (y : Fin D → ℝ) (s : Fin n → α)
    (i : ℕ) (hi : i ≤ n) (j : Fin D) : backwardAt U y s i hi j =
      (∑ r : Fin (n - i), q ^ (r.val + 1) * bitReal (U (s ⟨i + r.val, by omega⟩) j)) +
        q ^ (n - i) * y j := backwardCoord_unroll U y _ j

/-- At seed one, reading bit zero hits the common boundary and belongs to the opposite half-bin. -/
theorem seed_one_boundary :
    let U := fun b : Bool => fun _ : Fin 1 => b
    let p := forwardCoord U (fun _ => 1) (fun _ : Fin 1 => false)
    p 0 = 1 / 2 ∧ p ∉ cellHalfOpen U (fun _ : Fin 1 => false) ∧
      p ∈ cellHalfOpen U (fun _ : Fin 1 => true) := by
  dsimp only
  have h (j : Fin 1) : forwardCoord (fun b : Bool => fun _ : Fin 1 => b) (fun _ => 1)
      (fun _ : Fin 1 => false) j = 1 / 2 := by norm_num [forwardCoord, bitReal]
  refine ⟨h 0, fun hm => ?_, fun j => ?_⟩
  · have hh := (hm 0).2
    norm_num [h, cellLower, Fin.sum_univ_one, bitReal] at hh
  · norm_num [h, cellLower, Fin.sum_univ_one, bitReal, Set.mem_Ico]

/-- Reading a zero vertex once or twice from the origin gives the same point at unequal lengths. -/
theorem origin_collision (U : α → Fin D → Bool) (a : α) (ha : U a = fun _ => false) :
    forwardCoord U 0 (fun _ : Fin 1 => a) = 0 ∧ forwardCoord U 0 (fun _ : Fin 2 => a) = 0 := by
  constructor <;> funext j <;> norm_num [forwardCoord, ha, bitReal, Fin.init]

/-- Jeffrey's square with letters numbered A, C, G, T in that order: the respective corners are
`(0,0)`, `(0,1)`, `(1,1)`, `(1,0)`. -/
def dnaVertex : Fin 4 ≃ (Fin 2 → Bool) where
  toFun := ![![false, false], ![false, true], ![true, true], ![true, false]]
  invFun f := if f 0 then (if f 1 then 2 else 3) else (if f 1 then 1 else 0)
  left_inv a := by fin_cases a <;> rfl
  right_inv f := by
    funext j
    fin_cases j <;> cases h₀ : f 0 <;> cases h₁ : f 1 <;> simp [h₀, h₁]

end Cslib.Bioinformatics.Motifs.ChaosGameRepresentation
