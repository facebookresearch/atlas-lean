/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

/-!
# A height interval from the conductor-thirty-seven duplication quartics
-/

namespace WeierstrassCurve
open Filter Topology Polynomial
private abbrev F {R : Type*} [CommRing R] (a b : R) :=
  a ^ 4 + 2 * a ^ 2 * b ^ 2 - 2 * a * b ^ 3 + b ^ 4

private abbrev G {R : Type*} [CommRing R] (a b : R) :=
  4 * a ^ 3 * b - 4 * a * b ^ 3 + b ^ 4

private def H (s : ℤ × ℤ) : ℕ :=
  max s.1.natAbs s.2.natAbs

private def raw (s : ℤ × ℤ) : ℤ × ℤ :=
  (F s.1 s.2, G s.1 s.2)

private def step (s : ℤ × ℤ) : ℤ × ℤ :=
  let q := raw s
  let g : ℤ := q.1.gcd q.2
  (q.1 / g, q.2 / g)

private def orbit : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => step (orbit n)

private lemma bezout (a b : ℤ) :
    (2368 * b ^ 3 - 1776 * a ^ 2 * b) * F a b +
          (-999 * b ^ 3 + 740 * a * b ^ 2 + 444 * a ^ 3) * G a b =
        1369 * b ^ 7 ∧
      (1369 * a ^ 3 + 148 * b * a ^ 2 - 962 * b ^ 2 * a + 222 * b ^ 3) * F a b +
          (-37 * a ^ 3 - 444 * b * a ^ 2 + 518 * b ^ 2 * a - 222 * b ^ 3) * G a b =
        1369 * a ^ 7 :=
  by constructor <;> dsimp [F, G] <;> ring

private lemma gcdBound (s : ℤ × ℤ) (h : s.1.gcd s.2 = 1) :
    (raw s).1.gcd (raw s).2 ∣ 1369 := by
  obtain ⟨a, b⟩ := s; let g : ℤ := Int.gcd (F a b) (G a b)
  have df : g ∣ F a b := Int.gcd_dvd_left ..; have dg : g ∣ G a b := Int.gcd_dvd_right ..
  obtain ⟨eb, ea⟩ := bezout a b
  have da : g ∣ 1369 * a ^ 7 :=
    ea ▸ dvd_add (dvd_mul_of_dvd_right df _) (dvd_mul_of_dvd_right dg _)
  have db : g ∣ 1369 * b ^ 7 :=
    eb ▸ dvd_add (dvd_mul_of_dvd_right df _) (dvd_mul_of_dvd_right dg _)
  have cp : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr h
  obtain ⟨u, v, e⟩ := (show IsCoprime (a ^ 7) (b ^ 7) from cp.pow)
  have d : g ∣ u * (1369 * a ^ 7) + v * (1369 * b ^ 7) :=
    dvd_add (dvd_mul_of_dvd_right da _) (dvd_mul_of_dvd_right db _)
  have z : u * (1369 * a ^ 7) + v * (1369 * b ^ 7) = 1369 := by
    linear_combination 1369 * e
  rw [z] at d; exact Int.natCast_dvd_natCast.mp d

private lemma arch (a b : ℝ) :
    let h := max |a| |b|
    h ^ 4 ≤ 2 * max |F a b| |G a b| ∧ max |F a b| |G a b| ≤ 9 * h ^ 4 := by
  intro h; have ha : |a| ≤ h := le_max_left ..; have hb : |b| ≤ h := le_max_right ..
  have h0 : 0 ≤ h := (abs_nonneg _).trans ha; have H4 : 0 ≤ h ^ 4 := by positivity
  have fa : a ^ 4 ≤ F a b := by
    dsimp [F]
    nlinarith [sq_nonneg (a * b - b ^ 2), sq_nonneg (a * b)]
  have fb : b ^ 4 ≤ 2 * F a b := by
    dsimp [F]
    nlinarith [sq_nonneg (2 * a * b - b ^ 2), sq_nonneg (a ^ 2)]
  have lo : F a b ≤ max |F a b| |G a b| := (le_abs_self _).trans (le_max_left ..)
  have p (i j : ℕ) : |a| ^ i * |b| ^ j ≤ h ^ (i + j) := by rw [pow_add]; gcongr
  have triangle (x y : ℝ) : |x - y| ≤ |x| + |y| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  have f : |F a b| ≤ 6 * h ^ 4 := by
    calc
      _ ≤ |a| ^ 4 + 2 * (|a| ^ 2 * |b| ^ 2) + 2 * (|a| * |b| ^ 3) + |b| ^ 4 := by
        dsimp [F]
        calc
          _ ≤ |a ^ 4 + 2 * a ^ 2 * b ^ 2 - 2 * a * b ^ 3| + |b ^ 4| := abs_add_le ..
          _ ≤ (|a ^ 4| + |2 * a ^ 2 * b ^ 2| + |2 * a * b ^ 3|) + |b ^ 4| := by
            linarith [triangle (a ^ 4 + 2 * a ^ 2 * b ^ 2) (2 * a * b ^ 3),
              abs_add_le (a ^ 4) (2 * a ^ 2 * b ^ 2)]
          _ = _ := by
            rw [abs_pow, abs_mul, abs_mul, abs_pow, abs_pow, abs_mul, abs_mul, abs_pow,
              abs_pow]
            norm_num; ring
      _ ≤ h ^ 4 + 2 * (h ^ 2 * h ^ 2) + 2 * (h * h ^ 3) + h ^ 4 := by gcongr
      _ = _ := by ring
  have g : |G a b| ≤ 9 * h ^ 4 := by
    calc
      _ ≤ |4 * a ^ 3 * b| + |4 * a * b ^ 3| + |b ^ 4| := by
        dsimp [G]
        linarith [abs_add_le (4 * a ^ 3 * b - 4 * a * b ^ 3) (b ^ 4),
          triangle (4 * a ^ 3 * b) (4 * a * b ^ 3)]
      _ = 4 * (|a| ^ 3 * |b|) + 4 * (|a| * |b| ^ 3) + |b| ^ 4 := by
        simp [abs_mul, abs_pow]; ring
      _ ≤ 4 * (h ^ 3 * h) + 4 * (h * h ^ 3) + h ^ 4 := by gcongr
      _ = _ := by ring
  refine ⟨?_, max_le (by linarith) g⟩; rcases le_total |a| |b| with k | k
  · change (max |a| |b|) ^ 4 ≤ _; rw [max_eq_right k]
    rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ b ^ 4)]; linarith
  · change (max |a| |b|) ^ 4 ≤ _; rw [max_eq_left k]
    rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ a ^ 4)]
    nlinarith [sq_nonneg (a ^ 2)]

private lemma normalized (s : ℤ × ℤ) (h : s.1.gcd s.2 = 1) :
    (step s).1.gcd (step s).2 = 1 ∧ H (raw s) = ((raw s).1.gcd (raw s).2) * H (step s) := by
  let x := (raw s).1; let y := (raw s).2; let g := x.gcd y
  have pos : 0 < g := Nat.pos_of_dvd_of_pos (gcdBound s h) (by decide)
  have xx : (g : ℤ) * (step s).1 = x := Int.mul_ediv_cancel' (Int.gcd_dvd_left ..)
  have yy : (g : ℤ) * (step s).2 = y := Int.mul_ediv_cancel' (Int.gcd_dvd_right ..)
  have eq := Int.gcd_mul_left (g : ℤ) (step s).1 (step s).2; rw [xx, yy] at eq
  change g = g * ((step s).1.gcd (step s).2) at eq
  refine ⟨Nat.eq_of_mul_eq_mul_left pos (eq.symm.trans (Nat.mul_one g).symm), ?_⟩
  change max x.natAbs y.natAbs = g * _
  calc
    _ = max (((g : ℤ) * (step s).1).natAbs) (((g : ℤ) * (step s).2).natAbs) := by
      rw [xx, yy]
    _ = _ := by simp [H, Int.natAbs_mul, Nat.mul_max_mul_left]

private lemma prim (n : ℕ) : (orbit n).1.gcd (orbit n).2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => exact (normalized _ ih).1

private lemma Hpos (s : ℤ × ℤ) (h : s.1.gcd s.2 = 1) : 0 < H s := by
  by_contra! hz
  change max _ _ ≤ 0 at hz; have a : s.1 = 0 := Int.natAbs_eq_zero.mp (by omega)
  have b : s.2 = 0 := Int.natAbs_eq_zero.mp (by omega); simp_all

private lemma castH (s : ℤ × ℤ) : (H s : ℝ) = max |(s.1 : ℝ)| |(s.2 : ℝ)| := by
  have lift (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
    cases z with
    | ofNat n => simp
    | negSucc n =>
      suffices (n : ℝ) + 1 = |-1 + -(n : ℝ)| by simpa using this
      rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n] : -1 + -(n : ℝ) ≤ 0)]
      ring
  change ((max s.1.natAbs s.2.natAbs : ℕ) : ℝ) = _; rw [Nat.cast_max, lift, lift]

private lemma estimates (s : ℤ × ℤ) (h : s.1.gcd s.2 = 1) :
    (H s : ℝ) ^ 4 ≤ 2738 * H (step s) ∧ (H (step s) : ℝ) ≤ 9 * (H s : ℝ) ^ 4 := by
  have eq : (H (raw s) : ℝ) = max |F (s.1 : ℝ) (s.2 : ℝ)| |G (s.1 : ℝ) (s.2 : ℝ)| := by
    rw [castH]; simp [raw, F, G]
  have ar := arch (s.1 : ℝ) (s.2 : ℝ); rw [← eq, ← castH] at ar
  have e := congrArg (Nat.cast (R := ℝ)) (normalized s h).2; rw [Nat.cast_mul] at e
  let g := (raw s).1.gcd (raw s).2; have gd : g ∣ 1369 := gcdBound _ h
  have lo : 1 ≤ g := Nat.pos_of_dvd_of_pos gd (by decide)
  have hi : g ≤ 1369 := Nat.le_of_dvd (by decide) gd
  have hp : 0 ≤ (H (step s) : ℝ) := by positivity
  change (H (raw s) : ℝ) = (g : ℝ) * H (step s) at e; rw [e] at ar
  have l : (1 : ℝ) ≤ g := by exact_mod_cast lo
  have u : (g : ℝ) ≤ 1369 := by exact_mod_cast hi
  exact
    ⟨by nlinarith [ar.1, mul_nonneg (sub_nonneg.mpr u) hp], by
      nlinarith [ar.2, mul_nonneg (sub_nonneg.mpr l) hp]⟩

private noncomputable abbrev ht (n : ℕ) :=
  Real.log (H (orbit n) : ℝ)

private lemma logBounds (n : ℕ) :
    4 * ht n - Real.log 2738 ≤ ht (n + 1) ∧ ht (n + 1) ≤ 4 * ht n + Real.log 9 := by
  have p : (0 : ℝ) < H (orbit n) := by exact_mod_cast Hpos _ (prim n)
  have q : (0 : ℝ) < H (orbit (n + 1)) := by exact_mod_cast Hpos _ (prim (n + 1))
  obtain ⟨lo, hi⟩ := estimates _ (prim n); have l := Real.log_le_log (pow_pos p 4) lo
  have u := Real.log_le_log q hi
  change
    Real.log ((H (orbit n) : ℝ) ^ 4) ≤ Real.log (2738 * (H (orbit (n + 1)) : ℝ)) at l
  rw [Real.log_pow, Real.log_mul (by norm_num) q.ne'] at l
  rw [Real.log_mul (by norm_num) (pow_pos p 4).ne', Real.log_pow] at u
  norm_num only [Nat.cast_ofNat] at l u; dsimp [ht]; constructor <;> linarith

private lemma heightInterval (t : ℝ)
    (limit : Tendsto (fun n : ℕ => ht n / 4 ^ n) atTop (𝓝 t)) (n : ℕ) :
    (ht n - Real.log 2738 / 3) / 4 ^ n ≤ t ∧ t ≤ (ht n + Real.log 9 / 3) / 4 ^ n := by
  let lo (n : ℕ) := (ht n - Real.log 2738 / 3) / 4 ^ n
  let hi (n : ℕ) := (ht n + Real.log 9 / 3) / 4 ^ n
  have lm : Monotone lo :=
    monotone_nat_of_le_succ fun i => by
      dsimp [lo]
      rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
      have h := logBounds i
      nlinarith [mul_nonneg (sub_nonneg.mpr h.1) (by positivity : 0 ≤ (4 : ℝ) ^ i)]
  have hm : Antitone hi :=
    antitone_nat_of_succ_le fun i => by
      dsimp [hi]
      rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
      have h := logBounds i
      nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (by positivity : 0 ≤ (4 : ℝ) ^ i)]
  have err (b : ℝ) : Tendsto (fun n : ℕ => b / 4 ^ n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, inv_pow] using
      (tendsto_const_nhds (x := b)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (4 : ℝ)⁻¹ by norm_num)
          (by norm_num))
  exact
    ⟨lm.ge_of_tendsto (by simpa [lo, sub_div] using limit.sub (err (Real.log 2738 / 3)))
        n,
      hm.le_of_tendsto (by simpa [hi, add_div] using limit.add (err (Real.log 9 / 3))) n⟩

private lemma width (h : ℝ) :
    (h + Real.log 9 / 3) / 4 ^ 7 - (h - Real.log 2738 / 3) / 4 ^ 7 < 0.00021 := by
  have b :=
    Real.log_le_log (by norm_num : 0 < (24642 : ℝ) ^ 3)
      (by norm_num : (24642 : ℝ) ^ 3 ≤ 2 ^ 44)
  rw [Real.log_pow, Real.log_pow, show (24642 : ℝ) = 9 * 2738 by norm_num,
    Real.log_mul (by norm_num) (by norm_num)] at b
  norm_num only [Nat.cast_ofNat] at b; norm_num1; linarith [Real.log_two_lt_d9]

private lemma reduceRes (a b q r : ℚ[X]) (m n k j : ℕ) (deg : m = k + j)
    (eq : a = r + b * q) (hq : q.natDegree + n ≤ m) (hb : b.natDegree ≤ n)
    (hr : r.natDegree ≤ k) :
    a.resultant b m n = (-1 : ℚ) ^ (n * m) * b.coeff n ^ j * b.resultant r n k := by
  rw [eq, resultant_add_mul_left r b q m n hq hb, deg,
    resultant_add_left_deg r b k n j hr, resultant_comm r b k n]
  rw [mul_assoc, ← mul_assoc (b.coeff n ^ j), mul_comm (b.coeff n ^ j)]
  simp only [← mul_assoc, ← pow_add]; ring_nf

private lemma firstRes : (F X 1 : ℚ[X]).resultant (G X 1) 4 3 = 1369 := by
  let t0 : ℚ[X] := C (1 : ℚ) + C (-2 : ℚ) * X + C (2 : ℚ) * X ^ 2 + C (1 : ℚ) * X ^ 4
  let t1 : ℚ[X] := C (1 : ℚ) + C (-4 : ℚ) * X + C (4 : ℚ) * X ^ 3
  let t2 : ℚ[X] := C (1 : ℚ) + C (-9 / 4 : ℚ) * X + C (3 : ℚ) * X ^ 2
  let t3 : ℚ[X] := C (-37 / 12 : ℚ) * X
  let t4 : ℚ[X] := C (1 : ℚ)
  let q0 : ℚ[X] := C (1 / 4 : ℚ) * X
  have e0 : t0 = t2 + t1 * q0 := by
    apply Polynomial.funext; intro x
    simp [t0, t1, t2, q0]; ring
  have red0 :=
    reduceRes t0 t1 q0 t2 4 3 2 2 rfl e0
      (by
        have h : q0.natDegree ≤ 1 := by dsimp [q0]; compute_degree!
        omega)
      (by dsimp [t1]; compute_degree!) (by dsimp [t2]; compute_degree!)
  have c0 : t1.coeff 3 = (4 : ℚ) := by
    simp only [t1, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  let q1 : ℚ[X] := C (1 : ℚ) + C (4 / 3 : ℚ) * X
  have e1 : t1 = t3 + t2 * q1 := by
    apply Polynomial.funext; intro x
    simp [t1, t2, t3, q1]; ring
  have red1 :=
    reduceRes t1 t2 q1 t3 3 2 1 2 rfl e1
      (by
        have h : q1.natDegree ≤ 1 := by dsimp [q1]; compute_degree!
        omega)
      (by dsimp [t2]; compute_degree!) (by dsimp [t3]; compute_degree!)
  have c1 : t2.coeff 2 = (3 : ℚ) := by
    simp only [t2, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  let q2 : ℚ[X] := C (27 / 37 : ℚ) + C (-36 / 37 : ℚ) * X
  have e2 : t2 = t4 + t3 * q2 := by
    apply Polynomial.funext; intro x
    simp [t2, t3, t4, q2]; ring
  have red2 :=
    reduceRes t2 t3 q2 t4 2 1 0 2 rfl e2
      (by
        have h : q2.natDegree ≤ 1 := by dsimp [q2]; compute_degree!
        omega)
      (by dsimp [t3]; compute_degree!) (by dsimp [t4]; compute_degree!)
  have c2 : t3.coeff 1 = (-37 / 12 : ℚ) := by
    simp only [t3, coeff_C_mul, coeff_X]
    norm_num
  have init : (F X 1 : ℚ[X]) = t0 ∧ (G X 1 : ℚ[X]) = t1 := by
    constructor <;> dsimp [F, G, t0, t1] <;> norm_num [map_ofNat] <;> ring
  rw [init.1, init.2, red0, c0, red1, c1, red2, c2, show t4 = C (1 : ℚ) from rfl,
    resultant_C_zero_right]
  norm_num

private lemma otherRes : (F 1 X : ℚ[X]).resultant (G 1 X) 4 4 = 1369 := by
  let t0 : ℚ[X] := C (1 : ℚ) + C (2 : ℚ) * X ^ 2 + C (-2 : ℚ) * X ^ 3 + C (1 : ℚ) * X ^ 4
  let t1 : ℚ[X] := C (4 : ℚ) * X + C (-4 : ℚ) * X ^ 3 + C (1 : ℚ) * X ^ 4
  let t2 : ℚ[X] := C (1 : ℚ) + C (-4 : ℚ) * X + C (2 : ℚ) * X ^ 2 + C (2 : ℚ) * X ^ 3
  let t3 : ℚ[X] := C (5 / 2 : ℚ) + C (-13 / 2 : ℚ) * X + C (7 : ℚ) * X ^ 2
  let t4 : ℚ[X] := C (-37 / 98 : ℚ) + C (-111 / 98 : ℚ) * X
  let t5 : ℚ[X] := C (49 / 9 : ℚ)
  let q0 : ℚ[X] := C (1 : ℚ)
  have e0 : t0 = t2 + t1 * q0 := by
    apply Polynomial.funext; intro x
    simp [t0, t1, t2, q0]; ring
  have red0 :=
    reduceRes t0 t1 q0 t2 4 4 3 1 rfl e0
      (by
        have h : q0.natDegree ≤ 0 := by dsimp [q0]; compute_degree!
        omega)
      (by dsimp [t1]; compute_degree!) (by dsimp [t2]; compute_degree!)
  have c0 : t1.coeff 4 = (1 : ℚ) := by
    simp only [t1, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]; norm_num
  let q1 : ℚ[X] := C (-5 / 2 : ℚ) + C (1 / 2 : ℚ) * X
  have e1 : t1 = t3 + t2 * q1 := by
    apply Polynomial.funext; intro x
    simp [t1, t2, t3, q1]; ring
  have red1 :=
    reduceRes t1 t2 q1 t3 4 3 2 2 rfl e1
      (by
        have h : q1.natDegree ≤ 1 := by dsimp [q1]; compute_degree!
        omega)
      (by dsimp [t2]; compute_degree!) (by dsimp [t3]; compute_degree!)
  have c1 : t2.coeff 3 = (2 : ℚ) := by
    simp only [t2, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  let q2 : ℚ[X] := C (27 / 49 : ℚ) + C (2 / 7 : ℚ) * X
  have e2 : t2 = t4 + t3 * q2 := by
    apply Polynomial.funext; intro x
    simp [t2, t3, t4, q2]; ring
  have red2 :=
    reduceRes t2 t3 q2 t4 3 2 1 2 rfl e2
      (by
        have h : q2.natDegree ≤ 1 := by dsimp [q2]; compute_degree!
        omega)
      (by dsimp [t3]; compute_degree!) (by dsimp [t4]; compute_degree!)
  have c2 : t3.coeff 2 = (7 : ℚ) := by
    simp only [t3, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  let q3 : ℚ[X] := C (2597 / 333 : ℚ) + C (-686 / 111 : ℚ) * X
  have e3 : t3 = t5 + t4 * q3 := by
    apply Polynomial.funext; intro x
    simp [t3, t4, t5, q3]; ring
  have red3 :=
    reduceRes t3 t4 q3 t5 2 1 0 2 rfl e3
      (by
        have h : q3.natDegree ≤ 1 := by dsimp [q3]; compute_degree!
        omega)
      (by dsimp [t4]; compute_degree!) (by dsimp [t5]; compute_degree!)
  have c3 : t4.coeff 1 = (-111 / 98 : ℚ) := by
    simp only [t4, coeff_add, coeff_C_mul, coeff_X, coeff_C]; norm_num
  have init : (F 1 X : ℚ[X]) = t0 ∧ (G 1 X : ℚ[X]) = t1 := by
    constructor <;> dsimp [F, G, t0, t1] <;> norm_num [map_ofNat] <;> ring
  rw [init.1, init.2, red0, c0, red1, c1, red2, c2, red3, c3,
    show t5 = C (49 / 9 : ℚ) from rfl, resultant_C_zero_right]
  norm_num

private abbrev E37 : WeierstrassCurve ℚ :=
  ⟨0, 0, 1, -1, 0⟩

private abbrev source37 : WeierstrassCurve ℚ :=
  ⟨6, -3, 9, -16, -14⟩

private def change37 : VariableChange ℚ :=
  ⟨1, 2, 3, 4⟩

private lemma model37 : change37 • E37 = source37 := by
  ext <;>
    norm_num [change37, E37, source37, variableChange_a₁, variableChange_a₂,
      variableChange_a₃, variableChange_a₄, variableChange_a₆]

private noncomputable abbrev pt : E37.toAffine.Point :=
  .some 0 0 (by norm_num [Affine.nonsingular_iff, Affine.equation_iff, E37])

private abbrev rep (s : ℤ × ℤ) (p : E37.toAffine.Point) : Prop :=
  p.xRep 0 * (s.2 : ℚ) = p.xRep 1 * (s.1 : ℚ)

private lemma rawRep {s : ℤ × ℤ} {p : E37.toAffine.Point} (primitive : s.1.gcd s.2 = 1)
    (ok : rep s p) : rep (raw s) (2 • p) := by
  obtain ⟨a, b⟩ := s
  cases p with
  | zero =>
    change 1 * (b : ℚ) = 0 * (a : ℚ) at ok
    have bz : b = 0 := by exact_mod_cast (show (b : ℚ) = 0 by linarith)
    subst b; simp [rep, raw, F, G, Affine.Point.xRep, ← Affine.Point.zero_def]
  | some x y hn =>
    change x * (b : ℚ) = 1 * (a : ℚ) at ok; rw [one_mul] at ok
    have f : ((F a b : ℤ) : ℚ) = F x 1 * (b : ℚ) ^ 4 := by
      dsimp [F]; push_cast
      rw [← ok]; ring
    have g : ((G a b : ℤ) : ℚ) = G x 1 * (b : ℚ) ^ 4 := by
      dsimp [G]; push_cast
      rw [← ok]; ring
    have eq := (Affine.equation_iff ..).mp hn.1
    change y ^ 2 + 0 * x * y + 1 * y = x ^ 3 + 0 * x ^ 2 + (-1) * x + 0 at eq
    have gy : G x 1 = (2 * y + 1) ^ 2 := by dsimp [G]; linear_combination -4 * eq
    change
      ((2 : ℕ) • Affine.Point.some x y hn).xRep 0 * (((G a b : ℤ) : ℚ)) =
        ((2 : ℕ) • Affine.Point.some x y hn).xRep 1 * (((F a b : ℤ) : ℚ))
    rw [two_nsmul, g, f]; by_cases ny : y = E37.toAffine.negY x y
    · rw [Affine.Point.xRep_add_self_of_Y_eq hn ny]
      change 1 * (G x 1 * (b : ℚ) ^ 4) = 0 * _
      have yz : 2 * y + 1 = 0 := by change y = -y - 0 * x - 1 at ny; linear_combination ny
      rw [gy, yz]; ring
    · rw [Affine.Point.xRep_add_self_of_Y_ne hn ny]
      have yn : 2 * y + 1 ≠ 0 := by
        intro h; apply ny; change y = -y - 0 * x - 1
        linear_combination h
      have nz : G x 1 ≠ 0 := gy ▸ pow_ne_zero _ yn
      change
        ((x ^ 4 - E37.b₄ * x ^ 2 - 2 * E37.b₆ * x - E37.b₈) /
              (4 * x ^ 3 + E37.b₂ * x ^ 2 + 2 * E37.b₄ * x + E37.b₆)) *
            (G x 1 * (b : ℚ) ^ 4) =
          1 * _
      have num : x ^ 4 - E37.b₄ * x ^ 2 - 2 * E37.b₆ * x - E37.b₈ = F x 1 := by
        norm_num [E37, b₂, b₄, b₆, b₈, F]
      have den : 4 * x ^ 3 + E37.b₂ * x ^ 2 + 2 * E37.b₄ * x + E37.b₆ = G x 1 := by
        norm_num [E37, b₂, b₄, b₆, G]; ring
      rw [num, den, one_mul, ← mul_assoc, div_mul_cancel₀ _ nz]

private lemma repStep {s : ℤ × ℤ} {P : E37.toAffine.Point} (h : s.1.gcd s.2 = 1)
    (ok : rep s P) : rep (step s) (2 • P) := by
  let g : ℤ := (raw s).1.gcd (raw s).2
  have gn : g ≠ 0 := by
    dsimp only [g]
    exact_mod_cast (Nat.pos_of_dvd_of_pos (gcdBound s h) (by decide)).ne'
  have xx : g * (step s).1 = (raw s).1 := Int.mul_ediv_cancel' (Int.gcd_dvd_left ..)
  have yy : g * (step s).2 = (raw s).2 := Int.mul_ediv_cancel' (Int.gcd_dvd_right ..)
  have eq := rawRep h ok; dsimp only [rep] at eq ⊢
  rw [← xx, ← yy, Int.cast_mul, Int.cast_mul] at eq
  apply mul_left_cancel₀ (by exact_mod_cast gn : (g : ℚ) ≠ 0); linear_combination eq

private lemma repOrbit (n : ℕ) : rep (orbit n) ((2 ^ n : ℕ) • pt) := by
  induction n with
  | zero => simp [rep, orbit, pt]
  | succ n ih => rw [pow_succ, mul_nsmul]; exact repStep (prim n) ih

/-- **A certified canonical-height interval for the conductor-thirty-seven point.**
The change $(x,y)\mapsto(x+2,y+3x+4)$ takes the point $(-2,2)$ in the worked example
to $P=(0,0)$ on $Y^2+Y=X^3-X$. Let $H_n$ be the maximum of the absolute values of
primitive homogeneous abscissa coordinates of $2^nP$. Start with $(0,1)$. At each step
apply the two duplication quartics and divide both outputs by their positive greatest
common divisor. The two affine resultants are $37^2$ and the common divisor divides
$37^2$. Before cancellation the output maximum lies between $H_n^4/2$ and $9H_n^4$.

The analytic input is precisely Milne's doubling-limit characterization: the canonical
height in the log-abscissa normalization is the limit of $\log(H_n)/4^n$. With this
input the lower and upper bounds after seven doublings are, respectively,
$(\log H_7-\log(2738)/3)/4^7$ and $(\log H_7+\log(9)/3)/4^7$. Their difference is
less than $0.00021$. The integer $H_7$ has 1208 binary digits. The proof uses the
ordinary Weierstrass duplication law and proves the coordinate recurrence. It does
not assume that $P$ generates the group of rational points.

Source: J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/EC2.pdf),
second edition, II, final worked example in §8, p. 83; IV, Lemmas 4.4–4.5 and the
doubling limit, pp. 123–125. The interval and its error bound are deductions. -/
public theorem conductor_thirty_seven_generator_height_interval :
    let E : WeierstrassCurve ℚ := ⟨0, 0, 1, -1, 0⟩
    let W : WeierstrassCurve ℚ := ⟨6, -3, 9, -16, -14⟩
    let v : VariableChange ℚ := ⟨1, 2, 3, 4⟩
    let f (s : ℤ × ℤ) := s.1 ^ 4 + 2 * s.1 ^ 2 * s.2 ^ 2 - 2 * s.1 * s.2 ^ 3 + s.2 ^ 4
    let g (s : ℤ × ℤ) := 4 * s.1 ^ 3 * s.2 - 4 * s.1 * s.2 ^ 3 + s.2 ^ 4
    let next (s : ℤ × ℤ) :=
      let d : ℤ := (f s).gcd (g s)
      (f s / d, g s / d)
    let size (s : ℤ × ℤ) := max s.1.natAbs s.2.natAbs
    let x : Polynomial ℚ := Polynomial.X
    v • E = W ∧
      W.Δ = 37 ∧
        E.Δ = 37 ∧
          W.toAffine.Equation (-2) 2 ∧
            (x ^ 4 + 2 * x ^ 2 - 2 * x + 1).resultant (4 * x ^ 3 - 4 * x + 1) 4 3 = 1369 ∧
              (1 + 2 * x ^ 2 - 2 * x ^ 3 + x ^ 4).resultant (4 * x - 4 * x ^ 3 + x ^ 4) 4
                    4 =
                  1369 ∧
                (∀ s : ℤ × ℤ,
                    s.1.gcd s.2 = 1 →
                      (f s).gcd (g s) ∣ 1369 ∧
                        (next s).1.gcd (next s).2 = 1 ∧
                          (size s : ℝ) ^ 4 ≤ 2738 * size (next s) ∧
                            (size (next s) : ℝ) ≤ 9 * (size s : ℝ) ^ 4) ∧
                  ∃ h : E.toAffine.Nonsingular 0 0,
                    ∃ pair : ℕ → ℤ × ℤ,
                      pair 0 = (0, 1) ∧
                        (∀ n, pair (n + 1) = next (pair n)) ∧
                          (∀ n,
                              (pair n).1.gcd (pair n).2 = 1 ∧
                                let pt : E.toAffine.Point := .some 0 0 h
                                let R := (2 ^ n : ℕ) • pt
                                R.xRep 0 * (pair n).2 = R.xRep 1 * (pair n).1) ∧
                            2 ^ 1207 ≤ size (pair 7) ∧
                              size (pair 7) < 2 ^ 1208 ∧
                                ∀ t : ℝ,
                                  Tendsto
                                      (fun n : ℕ => Real.log (size (pair n) : ℝ) / 4 ^ n)
                                      atTop (𝓝 t) →
                                    let l :=
                                      (Real.log (size (pair 7) : ℝ) - Real.log 2738 / 3) /
                                        4 ^ 7
                                    let u :=
                                      (Real.log (size (pair 7) : ℝ) + Real.log 9 / 3) /
                                        4 ^ 7
                                    l ≤ t ∧ t ≤ u ∧ u - l < 0.00021 := by
  intro E W v f g next size x
  refine
    ⟨model37, by norm_num [W, Δ, b₂, b₄, b₆, b₈], by norm_num [E, Δ, b₂, b₄, b₆, b₈], by
      norm_num [W, Affine.equation_iff], ?_, ?_, fun s h =>
      ⟨gcdBound s h, (normalized s h).1, estimates s h⟩, ?_⟩
  · rw [show x ^ 4 + 2 * x ^ 2 - 2 * x + 1 = F x 1 by dsimp [F]; ring,
      show 4 * x ^ 3 - 4 * x + 1 = G x 1 by
    dsimp [G]; ring]
    exact firstRes
  · rw [show 1 + 2 * x ^ 2 - 2 * x ^ 3 + x ^ 4 = F 1 x by dsimp [F]; ring,
      show 4 * x - 4 * x ^ 3 + x ^ 4 = G 1 x by
    dsimp [G]; ring]
    exact otherRes
  · refine
      ⟨by norm_num [E, Affine.nonsingular_iff, Affine.equation_iff], orbit, rfl, fun _ =>
        rfl, fun n => ⟨prim n, repOrbit n⟩, ?_, ?_, ?_⟩
    · exact (by decide +kernel : 2 ^ 1207 ≤ H (orbit 7))
    · exact (by decide +kernel : H (orbit 7) < 2 ^ 1208)
    · intro t limit l u
      exact ⟨(heightInterval t limit 7).1, (heightInterval t limit 7).2, width _⟩


end WeierstrassCurve
