/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The secant criterion for diagonal stability of cyclic matrices

This module defines cyclic matrices of negative feedback loops and diagonal stability.
For a cycle of length `n + 1 ≥ 3` with positive diagonal and coupling coefficients, it proves
that diagonal stability is equivalent to the strict secant condition.

Positive diagonal scalings normalize the coefficients to a uniform cycle. A discrete
weighted path inequality gives the sharp cosine bound for the signed cycle; cosine and sine
vectors give the necessary bound for every positive diagonal Lyapunov multiplier.

Sources: M. Arcak, E. D. Sontag, "Diagonal stability of a class of cyclic systems and its
connection with the secant criterion", Automatica 42 (2006) 1531–1537, matrix (2), condition (3),
Theorem 1.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.SecantCriterionWanted

open Matrix

/-- The cyclic matrix of a negative feedback loop of length `n + 1`: diagonal entries `-α i`,
subdiagonal entries `β i` in position `(i + 1, i)` for `i < n`, the corner entry `-β n` in
position `(0, n)`, and zeros elsewhere. When `n = 0` (size `1 × 1`), the diagonal and corner
positions coincide and the diagonal entry `-α 0` takes precedence; the secant criterion requires
`n + 1 ≥ 3`. -/
noncomputable def cyclicMatrix {n : ℕ} (α β : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j =>
    if i = j then -α i
    else if (i : ℕ) = j + 1 then β j
    else if (i : ℕ) = 0 ∧ (j : ℕ) = n then -β j
    else 0

/-- `A` is diagonally stable: there is `d` with all entries positive such that
`diag(d) A + Aᵀ diag(d)` is negative definite. -/
def IsDiagonallyStable {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ) : Prop :=
  ∃ d : m → ℝ, (∀ i, 0 < d i) ∧ (-(diagonal d * A + Aᵀ * diagonal d)).PosDef

private theorem stable_mul_diagonal {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (r : m → ℝ) (hr : ∀ i, 0 < r i)
    (hA : IsDiagonallyStable A) : IsDiagonallyStable (A * diagonal r) := by
  rcases hA with ⟨d, hd, hp⟩
  have hinj : Function.Injective ((diagonal r).mulVec) := by
    intro x y hxy
    ext i
    have hi := congrFun hxy i
    simp only [mulVec_diagonal] at hi
    exact mul_left_cancel₀ (hr i).ne' hi
  refine ⟨fun i => d i * r i, fun i => mul_pos (hd i) (hr i), ?_⟩
  convert hp.conjTranspose_mul_mul_same hinj using 1
  ext i j
  simp only [diagonal_mul, mul_diagonal, transpose_mul, diagonal_transpose,
    diagonal_conjTranspose, star_trivial, Matrix.neg_apply, Matrix.add_apply,
    transpose_apply]
  ring

private theorem weighted_path_bound (n : ℕ) (c : ℝ) (f u : ℕ → ℝ)
    (hf : f (n + 1) = 0) (hu0 : u 0 = 0) (huend : u (n + 1) = 0)
    (hu : ∀ i, 1 ≤ i → i ≤ n → 0 < u i)
    (hrec : ∀ i, 1 ≤ i → i ≤ n → u (i - 1) + u (i + 1) = 2 * c * u i) :
    ∑ i ∈ Finset.range n, f (i + 1) * f (i + 2) ≤
      c * ∑ i ∈ Finset.range n, f (i + 1) ^ 2 := by
  have hterm (i : ℕ) (hi : i < n) :
      2 * (f (i + 1) * f (i + 2)) ≤
        u (i + 2) / u (i + 1) * f (i + 1) ^ 2 +
          u (i + 1) / u (i + 2) * f (i + 2) ^ 2 := by
    by_cases hil : i + 1 = n
    · have hie : i + 2 = n + 1 := by omega
      simp [hie, hf, huend]
    · have h1 := hu (i + 1) (by omega) (by omega)
      have h2 := hu (i + 2) (by omega) (by omega)
      have hsq := sq_nonneg (u (i + 2) * f (i + 1) - u (i + 1) * f (i + 2))
      apply (mul_le_mul_iff_right₀ (mul_pos h1 h2)).mp
      field_simp [h1.ne', h2.ne']
      nlinarith
  have hsum := Finset.sum_le_sum (fun i hi => hterm i (Finset.mem_range.mp hi))
  let g : ℕ → ℝ := fun i => u i / u (i + 1) * f (i + 1) ^ 2
  have hg0 : g 0 = 0 := by simp [g, hu0]
  have hgn : g n = 0 := by simp [g, hf]
  have hshift : ∑ i ∈ Finset.range n, g (i + 1) = ∑ i ∈ Finset.range n, g i := by
    have ht := Finset.sum_range_succ' g n
    rw [Finset.sum_range_succ, hg0, hgn, add_zero, add_zero] at ht
    exact ht.symm
  have hrecsum :
      (∑ i ∈ Finset.range n, u (i + 2) / u (i + 1) * f (i + 1) ^ 2) +
        (∑ i ∈ Finset.range n, u (i + 1) / u (i + 2) * f (i + 2) ^ 2) =
          2 * c * ∑ i ∈ Finset.range n, f (i + 1) ^ 2 := by
    change (∑ i ∈ Finset.range n, u (i + 2) / u (i + 1) * f (i + 1) ^ 2) +
      (∑ i ∈ Finset.range n, g (i + 1)) = _
    rw [hshift, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hup := hu (i + 1) (by omega) (by simpa using Finset.mem_range.mp hi)
    have hr := hrec (i + 1) (by omega) (by simpa using Finset.mem_range.mp hi)
    simp only [Nat.add_sub_cancel] at hr
    dsimp [g]
    field_simp [hup.ne']
    nlinarith [hr]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hrecsum] at hsum
  linarith

private theorem sine_path_bound (n : ℕ) (f : ℕ → ℝ) (hf : f (n + 1) = 0) :
    ∑ i ∈ Finset.range n, f (i + 1) * f (i + 2) ≤
      Real.cos (Real.pi / (n + 1)) * ∑ i ∈ Finset.range n, f (i + 1) ^ 2 := by
  let t := Real.pi / (n + 1)
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have ht : 0 < t := div_pos Real.pi_pos (by positivity)
  have hmul : ((n : ℝ) + 1) * t = Real.pi := by
    dsimp [t]
    exact mul_div_cancel₀ _ hn
  apply weighted_path_bound n (Real.cos t) f (fun i => Real.sin (i * t)) hf
  · simp
  · simpa only [Nat.cast_add, Nat.cast_one, hmul] using Real.sin_pi
  · intro i hi hin
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos (by exact_mod_cast (show 0 < i by omega)) ht
    · calc
        (i : ℝ) * t < ((n : ℝ) + 1) * t := by
          apply mul_lt_mul_of_pos_right _ ht
          exact_mod_cast (show i < n + 1 by omega)
        _ = Real.pi := hmul
  · intro i hi hin
    have hs : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
      simpa using (Nat.cast_sub hi : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - (1 : ℕ))
    rw [hs, Nat.cast_add, Nat.cast_one, sub_mul, add_mul, one_mul,
      Real.sin_sub, Real.sin_add]
    ring

private theorem cycle_cross_sum (n : ℕ) (c : ℝ) (f k : ℕ → ℝ)
    (hf : f (n + 1) = -f 0) (hk0 : k 0 = 1) (hk1 : k 1 = c)
    (hkn : k n = -c)
    (hrec : ∀ i, i < n → k i + k (i + 2) = 2 * c * k (i + 1)) :
    (∑ i ∈ Finset.range (n + 1), f i * k (i + 1)) +
      (∑ i ∈ Finset.range (n + 1), k i * f (i + 1)) =
        2 * c * ∑ i ∈ Finset.range (n + 1), f i * k i := by
  rw [Finset.sum_range_succ' (fun i => f i * k (i + 1)),
    Finset.sum_range_succ (fun i => k i * f (i + 1)),
    Finset.sum_range_succ' (fun i => f i * k i), hk0, hk1, hkn, hf]
  have hi :
      (∑ i ∈ Finset.range n, f (i + 1) * k (i + 2)) +
        (∑ i ∈ Finset.range n, k i * f (i + 1)) =
          2 * c * ∑ i ∈ Finset.range n, f (i + 1) * k (i + 1) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    calc
      f (i + 1) * k (i + 2) + k i * f (i + 1) =
        f (i + 1) * (k i + k (i + 2)) := by ring
      _ = 2 * c * (f (i + 1) * k (i + 1)) := by
        rw [hrec i (Finset.mem_range.mp hi)]
        ring
  linarith [hi]

private theorem cycle_energy_sub (n : ℕ) (c : ℝ) (f k : ℕ → ℝ)
    (hf : f (n + 1) = -f 0) (hk0 : k 0 = 1) (hk1 : k 1 = c)
    (hkn : k n = -c) (hkend : k (n + 1) = -1)
    (hrec : ∀ i, i < n → k i + k (i + 2) = 2 * c * k (i + 1)) :
    c * (∑ i ∈ Finset.range (n + 1), (f i - f 0 * k i) ^ 2) -
      (∑ i ∈ Finset.range (n + 1),
        (f i - f 0 * k i) * (f (i + 1) - f 0 * k (i + 1))) =
          c * (∑ i ∈ Finset.range (n + 1), f i ^ 2) -
            (∑ i ∈ Finset.range (n + 1), f i * f (i + 1)) := by
  have hc := cycle_cross_sum n c f k hf hk0 hk1 hkn hrec
  have hck := cycle_cross_sum n c k k (by rw [hk0, hkend]) hk0 hk1 hkn hrec
  have hsq :
      (∑ i ∈ Finset.range (n + 1), (f i - f 0 * k i) ^ 2) =
        (∑ i ∈ Finset.range (n + 1), f i ^ 2) -
          2 * f 0 * (∑ i ∈ Finset.range (n + 1), f i * k i) +
            f 0 ^ 2 * ∑ i ∈ Finset.range (n + 1), k i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hed :
      (∑ i ∈ Finset.range (n + 1),
        (f i - f 0 * k i) * (f (i + 1) - f 0 * k (i + 1))) =
        (∑ i ∈ Finset.range (n + 1), f i * f (i + 1)) -
          f 0 * ((∑ i ∈ Finset.range (n + 1), f i * k (i + 1)) +
            (∑ i ∈ Finset.range (n + 1), k i * f (i + 1))) +
              f 0 ^ 2 * ∑ i ∈ Finset.range (n + 1), k i * k (i + 1) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hke :
      c * (∑ i ∈ Finset.range (n + 1), k i ^ 2) =
        ∑ i ∈ Finset.range (n + 1), k i * k (i + 1) := by
    simpa only [← sq] using (show
      c * (∑ i ∈ Finset.range (n + 1), k i * k i) =
        ∑ i ∈ Finset.range (n + 1), k i * k (i + 1) by linarith [hck])
  rw [hsq, hed, hc, ← hke]
  ring

private theorem signed_cycle_bound (n : ℕ) (f : ℕ → ℝ)
    (hf : f (n + 1) = -f 0) :
    ∑ i ∈ Finset.range (n + 1), f i * f (i + 1) ≤
      Real.cos (Real.pi / (n + 1)) * ∑ i ∈ Finset.range (n + 1), f i ^ 2 := by
  let t := Real.pi / (n + 1)
  let k : ℕ → ℝ := fun i => Real.cos (i * t)
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hmul : ((n : ℝ) + 1) * t = Real.pi := by
    dsimp [t]
    exact mul_div_cancel₀ _ hn
  have hk0 : k 0 = 1 := by simp [k]
  have hk1 : k 1 = Real.cos t := by simp [k]
  have hkn : k n = -Real.cos t := by
    have hnt : (n : ℝ) * t = Real.pi - t := by linarith [hmul]
    simp [k, hnt, Real.cos_sub]
  have hke : k (n + 1) = -1 := by
    simp [k, Nat.cast_add, Nat.cast_one, hmul]
  have hrec (i : ℕ) (hi : i < n) : k i + k (i + 2) = 2 * Real.cos t * k (i + 1) := by
    have ha : (i : ℝ) * t = ((i : ℝ) + 1) * t - t := by ring
    have hb : ((i : ℝ) + 2) * t = ((i : ℝ) + 1) * t + t := by ring
    simp only [k, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [ha, hb, Real.cos_sub, Real.cos_add]
    ring
  let g : ℕ → ℝ := fun i => f i - f 0 * k i
  have hg0 : g 0 = 0 := by simp [g, hk0]
  have hge : g (n + 1) = 0 := by simp [g, hf, hke]
  have hbound := sine_path_bound n g hge
  have hid := cycle_energy_sub n (Real.cos t) f k hf hk0 hk1 hkn hke hrec
  change Real.cos t * (∑ i ∈ Finset.range (n + 1), g i ^ 2) -
    (∑ i ∈ Finset.range (n + 1), g i * g (i + 1)) = _ at hid
  rw [Finset.sum_range_succ' (fun i => g i ^ 2),
    Finset.sum_range_succ' (fun i => g i * g (i + 1)), hg0] at hid
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul, add_zero] at hid
  change _ ≤ Real.cos t * _ at hbound
  linarith

private theorem cyclic_mulVec_zero {n : ℕ} (hn : 0 < n)
    (α β x : Fin (n + 1) → ℝ) :
    (cyclicMatrix α β *ᵥ x) 0 = -α 0 * x 0 - β (Fin.last n) * x (Fin.last n) := by
  have hrow (j : Fin (n + 1)) : cyclicMatrix α β 0 j =
      (if j = 0 then -α 0 else 0) + (if j = Fin.last n then -β j else 0) := by
    by_cases hj0 : j = 0
    · subst j
      have hlast : (0 : Fin (n + 1)) ≠ Fin.last n := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      simp [cyclicMatrix, hlast]
    · have h0j : (0 : Fin (n + 1)) ≠ j := Ne.symm hj0
      have hlast : (j : ℕ) = n ↔ j = Fin.last n := by simp [Fin.ext_iff]
      simp [cyclicMatrix, hj0, h0j, hlast]
  simp only [mulVec, dotProduct]
  simp_rw [hrow, add_mul]
  rw [Finset.sum_add_distrib]
  simp
  ring

private theorem cyclic_mulVec_succ {n : ℕ} (α β x : Fin (n + 1) → ℝ) (i : Fin n) :
    (cyclicMatrix α β *ᵥ x) i.succ =
      -α i.succ * x i.succ + β i.castSucc * x i.castSucc := by
  have hrow (j : Fin (n + 1)) : cyclicMatrix α β i.succ j =
      (if j = i.succ then -α i.succ else 0) +
        (if j = i.castSucc then β j else 0) := by
    have hid : i.succ ≠ i.castSucc := by
      intro h
      have := congrArg Fin.val h
      simp at this
    have hsucc : (i : ℕ) = (j : ℕ) ↔ j = i.castSucc := by
      simp [Fin.ext_iff, eq_comm]
    by_cases hji : j = i.succ
    · subst j
      simp [cyclicMatrix, hid]
    · simp [cyclicMatrix, hji, Ne.symm hji, hsucc]
  simp only [mulVec, dotProduct]
  simp_rw [hrow, add_mul]
  rw [Finset.sum_add_distrib]
  simp

private def extendCycle {n : ℕ} (x : Fin (n + 1) → ℝ) (i : ℕ) : ℝ :=
  if h : i < n + 1 then x ⟨i, h⟩ else -x 0

private theorem signed_cycle_fin_bound {n : ℕ} (x : Fin (n + 1) → ℝ) :
    (∑ i : Fin n, x i.castSucc * x i.succ) - x 0 * x (Fin.last n) ≤
      Real.cos (Real.pi / (n + 1)) * ∑ i, x i ^ 2 := by
  let f := extendCycle x
  have hfe : f (n + 1) = -f 0 := by simp [f, extendCycle]
  have hbound := signed_cycle_bound n f hfe
  have hsq : (∑ i ∈ Finset.range (n + 1), f i ^ 2) = ∑ i, x i ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    simp [f, extendCycle, i.is_lt]
  have he : (∑ i ∈ Finset.range n, f i * f (i + 1)) =
      ∑ i : Fin n, x i.castSucc * x i.succ := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    have h1 : (i : ℕ) < n + 1 := by omega
    have h2 : (i : ℕ) + 1 < n + 1 := by omega
    simp only [f, extendCycle, dite_eq_left h1, dite_eq_left h2]
    rfl
  have hn : f n = x (Fin.last n) := by
    simp only [f, extendCycle, dite_eq_left (Nat.lt_succ_self n)]
    rfl
  have hf0 : f 0 = x 0 := by simp [f, extendCycle]
  rw [Finset.sum_range_succ, he, hsq, hn, hfe, hf0] at hbound
  simpa [sub_eq_add_neg, mul_comm] using hbound

private theorem cyclic_quadratic {n : ℕ} (hn : 0 < n)
    (a b : ℝ) (d x : Fin (n + 1) → ℝ) :
    x ⬝ᵥ (diagonal d * cyclicMatrix (fun _ => a) (fun _ => b)) *ᵥ x =
      -a * (∑ i, d i * x i ^ 2) +
        b * ((∑ i : Fin n, d i.succ * x i.succ * x i.castSucc) -
          d 0 * x 0 * x (Fin.last n)) := by
  rw [dotProduct_diagonal_mul_mulVec, Fin.sum_univ_succ]
  simp_rw [cyclic_mulVec_zero hn, cyclic_mulVec_succ]
  rw [Fin.sum_univ_succ]
  have hterm : (∑ i : Fin n,
      d i.succ * (x i.succ * (-a * x i.succ + b * x i.castSucc))) =
        -a * (∑ i : Fin n, d i.succ * x i.succ ^ 2) +
          b * ∑ i : Fin n, d i.succ * x i.succ * x i.castSucc := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hterm]
  ring

private theorem lyapunov_quadratic {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (d x : m → ℝ) :
    x ⬝ᵥ (-(diagonal d * A + Aᵀ * diagonal d)) *ᵥ x =
      -2 * (x ⬝ᵥ (diagonal d * A) *ᵥ x) := by
  have ht : Aᵀ * diagonal d = (diagonal d * A)ᵀ := by
    simp [transpose_mul, diagonal_transpose]
  rw [ht, neg_mulVec, add_mulVec, dotProduct_neg, dotProduct_add,
    dotProduct_transpose_mulVec]
  ring

private theorem uniform_cycle_sufficient {n : ℕ} (hn : 0 < n) (a b : ℝ) (hb : 0 < b)
    (hab : b * Real.cos (Real.pi / (n + 1)) < a) :
    IsDiagonallyStable (cyclicMatrix (fun _ : Fin (n + 1) => a) (fun _ => b)) := by
  refine ⟨fun _ => 1, fun _ => zero_lt_one, ?_⟩
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · rw [isHermitian_iff_isSymm]
    change _ᵀ = _
    simp [transpose_add, transpose_neg, add_comm]
  · intro x hx
    have hs : 0 < ∑ i, x i ^ 2 := by
      simpa only [dotProduct, star_trivial, ← sq] using
        (Matrix.dotProduct_star_self_pos_iff (v := x)).mpr hx
    have hbound := signed_cycle_fin_bound x
    have hpos := mul_pos (sub_pos.mpr hab) hs
    have hmul := mul_le_mul_of_nonneg_left hbound hb.le
    have hq := cyclic_quadratic hn a b (fun _ => 1) x
    simp only [diagonal_one, one_mul, one_mul] at hq
    simp only [star_trivial]
    rw [lyapunov_quadratic]
    simp only [diagonal_one, one_mul]
    rw [hq]
    have he : (∑ i : Fin n, x i.succ * x i.castSucc) =
        ∑ i : Fin n, x i.castSucc * x i.succ := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [he]
    nlinarith

private theorem uniform_cycle_necessary {n : ℕ} (hn : 0 < n) (a b : ℝ)
    (h : IsDiagonallyStable (cyclicMatrix (fun _ : Fin (n + 1) => a) (fun _ => b))) :
    b * Real.cos (Real.pi / (n + 1)) < a := by
  rcases h with ⟨d, hd, hp⟩
  let t := Real.pi / (n + 1)
  let v : Fin (n + 1) → ℝ := fun i => Real.cos (i * t)
  let w : Fin (n + 1) → ℝ := fun i => Real.sin (i * t)
  have hmul : ((n : ℝ) + 1) * t = Real.pi := by
    dsimp [t]
    exact mul_div_cancel₀ _ (by positivity)
  have hlast : v (Fin.last n) = -Real.cos t := by
    have hnt : (n : ℝ) * t = Real.pi - t := by linarith [hmul]
    simp [v, hnt, Real.cos_sub]
  have hedge (i : Fin n) : v i.succ * v i.castSucc + w i.succ * w i.castSucc =
      Real.cos t := by
    have hi : (((i : ℕ) : ℝ) + 1) * t - (i : ℝ) * t = t := by ring
    dsimp [v, w]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [← Real.cos_sub, hi]
  have hnorm : (∑ i, d i * v i ^ 2) + (∑ i, d i * w i ^ 2) = ∑ i, d i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_add]
    dsimp [v, w]
    rw [add_comm, Real.sin_sq_add_cos_sq, mul_one]
  have he : (∑ i : Fin n, d i.succ * v i.succ * v i.castSucc) +
      (∑ i : Fin n, d i.succ * w i.succ * w i.castSucc) =
        Real.cos t * ∑ i : Fin n, d i.succ := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    calc
      d i.succ * v i.succ * v i.castSucc + d i.succ * w i.succ * w i.castSucc =
        d i.succ * (v i.succ * v i.castSucc + w i.succ * w i.castSucc) := by ring
      _ = Real.cos t * d i.succ := by rw [hedge]; ring
  have hcorner : d 0 * v 0 * v (Fin.last n) + d 0 * w 0 * w (Fin.last n) =
      -d 0 * Real.cos t := by
    simp [v, w, hlast]
  have hc : ((∑ i : Fin n, d i.succ * v i.succ * v i.castSucc) -
      d 0 * v 0 * v (Fin.last n)) +
      ((∑ i : Fin n, d i.succ * w i.succ * w i.castSucc) -
        d 0 * w 0 * w (Fin.last n)) = Real.cos t * ∑ i, d i := by
    rw [Fin.sum_univ_succ]
    linarith [he, hcorner]
  have hq :
      (v ⬝ᵥ (diagonal d * cyclicMatrix (fun _ => a) (fun _ => b)) *ᵥ v) +
        (w ⬝ᵥ (diagonal d * cyclicMatrix (fun _ => a) (fun _ => b)) *ᵥ w) =
          (b * Real.cos t - a) * ∑ i, d i := by
    rw [cyclic_quadratic hn, cyclic_quadratic hn]
    calc
      _ = -a * ((∑ i, d i * v i ^ 2) + (∑ i, d i * w i ^ 2)) +
        b * (((∑ i : Fin n, d i.succ * v i.succ * v i.castSucc) -
          d 0 * v 0 * v (Fin.last n)) +
          ((∑ i : Fin n, d i.succ * w i.succ * w i.castSucc) -
            d 0 * w 0 * w (Fin.last n))) := by ring
      _ = _ := by rw [hnorm, hc]; ring
  have hv : v ≠ 0 := by
    intro hzero
    have := congrFun hzero 0
    simp [v] at this
  have hpos := hp.dotProduct_mulVec_pos hv
  have hnonneg := hp.posSemidef.dotProduct_mulVec_nonneg w
  simp only [star_trivial] at hpos hnonneg
  rw [lyapunov_quadratic] at hpos hnonneg
  have hnegative : (b * Real.cos t - a) * (∑ i, d i) < 0 := by linarith [hq]
  have hsum : 0 < ∑ i, d i := Finset.sum_pos (fun i _ => hd i) Finset.univ_nonempty
  by_contra hle
  have hnonnegative := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hle)) hsum.le
  exact (not_lt_of_ge hnonnegative) hnegative

private theorem stable_diagonal_mul {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (r : m → ℝ) (hr : ∀ i, 0 < r i)
    (hA : IsDiagonallyStable A) : IsDiagonallyStable (diagonal r * A) := by
  rcases hA with ⟨d, hd, hp⟩
  refine ⟨fun i => d i / r i, fun i => div_pos (hd i) (hr i), ?_⟩
  convert hp using 1
  ext i j
  simp only [Matrix.neg_apply, Matrix.add_apply, diagonal_mul, mul_diagonal,
    transpose_mul, diagonal_transpose, transpose_apply]
  field_simp [(hr i).ne', (hr j).ne']

private theorem stable_mul_diagonal_iff {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (r : m → ℝ) (hr : ∀ i, 0 < r i) :
    IsDiagonallyStable (A * diagonal r) ↔ IsDiagonallyStable A := by
  constructor
  · intro h
    have hinv : ∀ i, 0 < (r i)⁻¹ := fun i => inv_pos.mpr (hr i)
    have hp : diagonal r * diagonal (fun i => (r i)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      ext i
      simp [(hr i).ne']
    simpa only [mul_assoc, hp, mul_one] using
      stable_mul_diagonal (A * diagonal r) (fun i => (r i)⁻¹) hinv h
  · exact stable_mul_diagonal A r hr

private theorem stable_diagonal_mul_iff {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (r : m → ℝ) (hr : ∀ i, 0 < r i) :
    IsDiagonallyStable (diagonal r * A) ↔ IsDiagonallyStable A := by
  constructor
  · intro h
    have hinv : ∀ i, 0 < (r i)⁻¹ := fun i => inv_pos.mpr (hr i)
    have hp : diagonal (fun i => (r i)⁻¹) * diagonal r = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      ext i
      simp [(hr i).ne']
    simpa only [← mul_assoc, hp, one_mul] using
      stable_diagonal_mul (diagonal r * A) (fun i => (r i)⁻¹) hinv h
  · exact stable_diagonal_mul A r hr

private theorem normalized_cyclic_stability {n : ℕ} (α β : Fin (n + 1) → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (γ : ℝ) (hγ : 0 < γ)
    (hpow : γ ^ (n + 1) = (∏ i, β i) / (∏ i, α i)) :
    IsDiagonallyStable (cyclicMatrix α β) ↔
      IsDiagonallyStable (cyclicMatrix (fun _ : Fin (n + 1) => 1) (fun _ => γ)) := by
  let r : Fin (n + 1) → ℝ := fun i => β i / (γ * α i)
  have hr : ∀ i, 0 < r i := fun i => div_pos (hβ i) (mul_pos hγ (hα i))
  have hpa : 0 < ∏ i, α i := Finset.prod_pos (fun i _ => hα i)
  have hpb : 0 < ∏ i, β i := Finset.prod_pos (fun i _ => hβ i)
  have hprod : ∏ i, r i = 1 := by
    simp only [r, Finset.prod_div_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, hpow]
    field_simp [hpa.ne', hpb.ne']
  let t : Fin (n + 1) → ℝ := Fin.partialProd (fun i : Fin n => r i.castSucc)
  have ht : ∀ i, 0 < t i := by
    intro i
    induction i using Fin.induction with
    | zero => simp [t]
    | succ i hi =>
      change 0 < Fin.partialProd (fun j : Fin n => r j.castSucc) i.succ
      rw [Fin.partialProd_succ]
      exact mul_pos hi (hr i.castSucc)
  have ht0 : t 0 = 1 := by simp [t]
  have htstep (i : Fin n) : t i.succ = t i.castSucc * r i.castSucc :=
    Fin.partialProd_succ _ i
  have htlast : t (Fin.last n) = ∏ i : Fin n, r i.castSucc := by
    change (List.take n (List.ofFn (fun i : Fin n => r i.castSucc))).prod = _
    rw [List.take_of_length_le (by simp)]
    exact Fin.prod_ofFn _
  have hcorner : β (Fin.last n) * t (Fin.last n) = γ * α (Fin.last n) := by
    have he : t (Fin.last n) * r (Fin.last n) = 1 := by
      rw [htlast, ← Fin.prod_univ_castSucc, hprod]
    dsimp [r] at he
    field_simp [hγ.ne', (hα (Fin.last n)).ne'] at he
    simpa [mul_comm] using he
  have heq : diagonal (fun i => (t i)⁻¹) *
      (cyclicMatrix α β * diagonal (fun i => (α i)⁻¹)) * diagonal t =
        cyclicMatrix (fun _ => 1) (fun _ => γ) := by
    ext i j
    simp only [diagonal_mul, mul_diagonal, cyclicMatrix]
    split_ifs with hij hsub hc
    · subst j
      field_simp [(ht i).ne', (hα i).ne']
    · have hjlt : (j : ℕ) < n := by omega
      let k : Fin n := ⟨j, hjlt⟩
      have hj : k.castSucc = j := Fin.ext rfl
      have hi : k.succ = i := Fin.ext (by simpa [k] using hsub.symm)
      rw [← hi, ← hj, htstep]
      dsimp [r]
      field_simp [(hα k.castSucc).ne', (hβ k.castSucc).ne', hγ.ne', (ht k.castSucc).ne']
    · have hi0 : i = 0 := Fin.ext hc.1
      have hjlast : j = Fin.last n := Fin.ext hc.2
      subst i
      subst j
      rw [ht0]
      simp only [inv_one, one_mul]
      field_simp [(hα (Fin.last n)).ne']
      nlinarith [hcorner]
    · simp
  have hti : ∀ i, 0 < (t i)⁻¹ := fun i => inv_pos.mpr (ht i)
  have hai : ∀ i, 0 < (α i)⁻¹ := fun i => inv_pos.mpr (hα i)
  have hs := (stable_mul_diagonal_iff
      (diagonal (fun i => (t i)⁻¹) * (cyclicMatrix α β * diagonal (fun i => (α i)⁻¹))) t ht).trans
    ((stable_diagonal_mul_iff (cyclicMatrix α β * diagonal (fun i => (α i)⁻¹))
      (fun i => (t i)⁻¹) hti).trans (stable_mul_diagonal_iff (cyclicMatrix α β)
        (fun i => (α i)⁻¹) hai))
  rw [heq] at hs
  exact hs.symm

/-- **Secant criterion** (Arcak–Sontag 2006, Theorem 1). Let `m = n + 1 ≥ 3` and let `α`, `β`
(indexed by `Fin m`) have all entries positive. The cyclic matrix with diagonal entries `-α_i`,
subdiagonal entries `β_i` and corner entry `-β_{m-1}` is diagonally stable if and only if
`(∏_i β_i)/(∏_i α_i) < sec(π/m)^m`, written as `(∏_i β_i)/(∏_i α_i) < (1/cos(π/m))^m`.

Source: M. Arcak and E. D. Sontag, "Diagonal stability of a class of cyclic systems and its
connection with the secant criterion", Automatica 42 (2006) 1531–1537, Theorem 1,
doi:10.1016/j.automatica.2006.04.009. -/
public theorem isDiagonallyStable_cyclicMatrix_iff {n : ℕ} (hn : 2 ≤ n)
    {α β : Fin (n + 1) → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) :
    IsDiagonallyStable (cyclicMatrix α β) ↔
      (∏ i, β i) / (∏ i, α i) < (1 / Real.cos (Real.pi / (n + 1))) ^ (n + 1) := by
  have hn0 : 0 < n := by omega
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hm : (3 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (show 3 ≤ n + 1 by omega)
  have ht : 0 < Real.pi / ((n : ℝ) + 1) := div_pos Real.pi_pos hden
  have hthalf : Real.pi / ((n : ℝ) + 1) < Real.pi / 2 := by
    rw [div_lt_iff₀ hden]
    nlinarith [Real.pi_pos]
  have hc : 0 < Real.cos (Real.pi / (n + 1)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hthalf⟩
  have hpa : 0 < ∏ i, α i := Finset.prod_pos (fun i _ => hα i)
  have hpb : 0 < ∏ i, β i := Finset.prod_pos (fun i _ => hβ i)
  have hr : 0 < (∏ i, β i) / (∏ i, α i) := div_pos hpb hpa
  let γ := ((∏ i, β i) / (∏ i, α i)) ^ (1 / ((n : ℝ) + 1))
  have hγ : 0 < γ := Real.rpow_pos_of_pos hr _
  have hpow : γ ^ (n + 1) = (∏ i, β i) / (∏ i, α i) := by
    dsimp [γ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    have he : (1 / ((n : ℝ) + 1)) * ((n + 1 : ℕ) : ℝ) = 1 := by
      simp only [Nat.cast_add, Nat.cast_one]
      field_simp [hden.ne']
    rw [he, Real.rpow_one]
  have hu : IsDiagonallyStable (cyclicMatrix (fun _ : Fin (n + 1) => 1) (fun _ => γ)) ↔
      γ * Real.cos (Real.pi / (n + 1)) < 1 :=
    ⟨uniform_cycle_necessary hn0 1 γ, uniform_cycle_sufficient hn0 1 γ hγ⟩
  rw [normalized_cyclic_stability α β hα hβ γ hγ hpow, hu, ← hpow,
    pow_lt_pow_iff_left₀ hγ.le (by positivity) (by omega), lt_div_iff₀ hc]

end WantedExt.Biology.Biophysics.SecantCriterionWanted
