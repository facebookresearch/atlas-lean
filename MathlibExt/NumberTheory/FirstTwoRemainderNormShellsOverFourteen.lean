/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Zsqrtd.ToReal
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The least two absolute remainder norms in a quadratic division

The descent by adjacent unit powers follows the ATLAS classification of the three signed
orbits at nineteen. Here two different signed norms occur. -/

namespace MetaMathlibExt
local instance fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance elevenPrime : Fact (Nat.Prime 11) := ⟨by decide⟩
private abbrev R :=
  Zsqrtd 14

private def u : Rˣ :=
  Units.mkOfMulEqOne ⟨15, 4⟩ ⟨15, -4⟩ (by decide)

private def reps : Fin 4 → R :=
  ![⟨3, 1⟩, ⟨-3, 1⟩, ⟨5, 1⟩, ⟨5, -1⟩]

private def signed (s : Bool) (z : R) :=
  if s then -z else z

private def F (p : Bool × Fin 4 × ℤ) : R :=
  signed p.1 (reps p.2.1) * ↑(u ^ p.2.2)

private lemma norms (k : ℤ) : ((u ^ k).val).norm = 1 := by
  have H (n : ℕ) (v : Rˣ) (h : v.val.norm = 1) : (v ^ n).val.norm = 1 := by
    induction n with
    | zero => rfl
    | succ n N => rw [pow_succ, Units.val_mul, Zsqrtd.norm_mul, N, h, one_mul]
  cases k with
  | ofNat n => exact H n u (by decide)
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact H _ u⁻¹ (by decide)

private lemma sur {z : R} (N : z.norm = -5 ∨ z.norm = 11) : ∃ p, F p = z := by
  classical
  let W (k : ℤ) := z * (u ^ k).val
  let P (n : ℕ) := ∃ k : ℤ, (W k).im.natAbs = n
  have ex : ∃ n, P n := ⟨_, 0, rfl⟩
  obtain ⟨k, K⟩ := Nat.find_spec ex
  let w := W k
  have H : w.norm = z.norm := by
    rw [show w = z * (u ^ k).val from rfl, Zsqrtd.norm_mul, norms, mul_one]
  have E : w.re ^ 2 - 14 * w.im ^ 2 = -5 ∨ w.re ^ 2 - 14 * w.im ^ 2 = 11 := by
    rw [← H] at N;
    simpa only [Zsqrtd.norm_def, pow_two, mul_assoc] using N
  have min (t : ℤ) : |w.im| ≤ |(W t).im| := by
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs];
    exact_mod_cast K.trans_le (Nat.find_min' ex (show P (W t).im.natAbs from ⟨t, rfl⟩))
  have plus : (W (k + 1)).im = 15 * w.im + 4 * w.re := by
    dsimp only [W];
    rw [zpow_add, zpow_one, Units.val_mul, ← mul_assoc]; change _ * 4 + _ * 15 = _; ring
  have minus : (W (k - 1)).im = 15 * w.im - 4 * w.re := by
    dsimp only [W];
    rw [zpow_sub, zpow_one, Units.val_mul, ← mul_assoc]; change _ * (-4) + _ * 15 = _; ring
  have bound : |w.im| ≤ 2 := by
    by_contra! h; have X := abs_nonneg w.re; have Y := abs_nonneg w.im
    have eq : |w.re| ^ 2 - 14 * |w.im| ^ 2 = -5 ∨ |w.re| ^ 2 - 14 * |w.im| ^ 2 = 11 := by
      simpa only [sq_abs] using E
    have sq : (3 : ℤ) ^ 2 ≤ |w.im| ^ 2 := pow_le_pow_left₀ (by decide) (by omega) 2
    have lo : 14 * |w.im| < 4 * |w.re| :=
      (sq_lt_sq₀ (by positivity) (by positivity)).mp
        (by rcases eq with eq | eq <;> nlinarith only [eq, sq])
    have hi : 4 * |w.re| < 16 * |w.im| :=
      (sq_lt_sq₀ (by positivity) (by positivity)).mp
        (by rcases eq with eq | eq <;> nlinarith only [eq, sq])
    have A := min (k + 1); have B := min (k - 1); rw [plus] at A; rw [minus] at B
    rw [le_abs] at A B;
    cases le_total 0 w.re <;> cases le_total 0 w.im <;>
        simp_all only [abs_of_nonneg, abs_of_nonpos] <;>
      omega
  have xb : |w.re| ≤ 12 := by
    have t := pow_le_pow_left₀ (abs_nonneg w.im) bound 2; rw [sq_abs] at t
    apply (sq_le_sq₀ (abs_nonneg _) (by decide)).mp; rw [sq_abs];
    rcases E with E | E <;> nlinarith only [E, t]
  have certificate :
    ∀ i : Fin 25,
      ∀ j : Fin 5,
        let x := (i.val : ℤ) - 12;
        let y := (j.val : ℤ) - 2
        (x ^ 2 - 14 * y ^ 2 = -5 ∨ x ^ 2 - 14 * y ^ 2 = 11) →
          ∃ s : Bool, ∃ l : Fin 4, signed s (reps l) = (⟨x, y⟩ : R) :=
    by decide +kernel
  let i : Fin 25 := ⟨(w.re + 12).toNat, by rw [abs_le] at xb; omega⟩
  let j : Fin 5 := ⟨(w.im + 2).toNat, by rw [abs_le] at bound; omega⟩
  obtain ⟨s, l, J⟩ :=
    certificate i j
      (by
        change
          ((w.re + 12).toNat - 12 : ℤ) ^ 2 - 14 * ((w.im + 2).toNat - 2 : ℤ) ^ 2 = -5 ∨
            ((w.re + 12).toNat - 12 : ℤ) ^ 2 - 14 * ((w.im + 2).toNat - 2 : ℤ) ^ 2 = 11
        rw [abs_le] at xb bound;
        simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ w.re + 12),
          Int.toNat_of_nonneg (by omega : 0 ≤ w.im + 2), add_sub_cancel_right] using E)
  have eq : signed s (reps l) = w := by
    rw [abs_le] at xb bound;
    simpa only [i, j, Int.toNat_of_nonneg (by omega : 0 ≤ w.re + 12),
      Int.toNat_of_nonneg (by omega : 0 ≤ w.im + 2), add_sub_cancel_right] using J
  refine ⟨(s, l, -k), ?_⟩; change signed s (reps l) * ↑(u ^ (-k)) = z
  rw [eq]; change z * ↑(u ^ k) * ↑(u ^ (-k)) = z; rw [mul_assoc, ← Units.val_mul, ← zpow_add];
  simp

private def e₅ : R →+* ZMod 5 :=
  Zsqrtd.lift ⟨2, by decide⟩

private def e₁₁ : R →+* ZMod 11 :=
  Zsqrtd.lift ⟨5, by decide⟩

private lemma inj : Function.Injective F := by
  rintro ⟨s, i, k⟩ ⟨t, j, l⟩ E
  have zero {p : ℕ} [Fact p.Prime] (e : R →+* ZMod p) (s : Bool) (i : Fin 4) (k : ℤ) :
    e (F (s, i, k)) = 0 ↔ e (reps i) = 0 := by
    have U : e ((u ^ k).val) ≠ 0 := ((u ^ k).isUnit.map e).ne_zero
    cases s <;> simp [F, signed, map_mul, mul_eq_zero, U]
  have same {p : ℕ} [Fact p.Prime] (e : R →+* ZMod p) : e (reps i) = 0 ↔ e (reps j) = 0 := by
    rw [← zero e s i k, ← zero e t j l, E]
  have normeq (a : Bool) (b : Fin 4) (n : ℤ) : (F (a, b, n)).norm = (reps b).norm := by
    rw [F, Zsqrtd.norm_mul, norms, mul_one]; cases a <;> simp [signed, Zsqrtd.norm_neg]
  have H : (reps i).norm = (reps j).norm := by rw [← normeq s i k, ← normeq t j l, E]
  have sep :
    ∀ i j : Fin 4,
      (reps i).norm = (reps j).norm →
        (e₅ (reps i) = 0 ↔ e₅ (reps j) = 0) → (e₁₁ (reps i) = 0 ↔ e₁₁ (reps j) = 0) → i = j :=
    by decide +kernel
  obtain rfl := sep i j H (same e₅) (same e₁₁)
  let f := Zsqrtd.toReal (d := 14) (by decide)
  have ugt : 1 < f u.val := by
    rw [Zsqrtd.toReal_apply]; change 1 < (15 : ℝ) + 4 * Real.sqrt 14
    linarith [Real.sqrt_nonneg 14]
  have gt : 0 < f (reps i) := by
    have H := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14); have h := Real.sqrt_nonneg 14
    fin_cases i <;> rw [Zsqrtd.toReal_apply] <;> norm_num [reps] <;> nlinarith
  have val (n : ℤ) : f ((u ^ n).val) = (f u.val) ^ n := by
    calc
      f ((u ^ n).val) = ((Units.map f.toMonoidHom (u ^ n)).val) := rfl
      _ = _ := by rw [map_zpow, Units.val_zpow_eq_zpow_val]; rfl
  have S := congrArg f E; change f (signed s (reps i) * _) = f (signed t (reps i) * _) at S
  rw [map_mul, map_mul, val, val] at S
  have P := zpow_pos (lt_trans zero_lt_one ugt) k;
  have Q := zpow_pos (lt_trans zero_lt_one ugt) l
  cases s <;> cases t <;>
    simp only [signed, Bool.false_eq_true, ite_false, ite_true, map_neg] at S
  all_goals
    first
    | exact (False.elim (by nlinarith only [S, mul_pos gt P, mul_pos gt Q]))
    | congr 2; apply (zpow_right_strictMono₀ ugt).injective; nlinarith [S]

private lemma smallNorm (q : R) (h : |((⟨1, 1⟩ : R) - 2 * q).norm| ≤ 11) :
    ((⟨1, 1⟩ : R) - 2 * q).norm = -5 ∨ ((⟨1, 1⟩ : R) - 2 * q).norm = 11 := by
  let n : ℤ := (1 - 2 * q.re) ^ 2 - 14 * (1 - 2 * q.im) ^ 2
  have E : ((⟨1, 1⟩ : R) - 2 * q).norm = n := by simp [n, Zsqrtd.norm_def]; ring
  rw [E] at h ⊢
  have C : (n : ZMod 8) = 3 := by
    dsimp [n]; push_cast;
    exact (by decide : ∀ x y : ZMod 8, (1 - 2 * x) ^ 2 - 14 * (1 - 2 * y) ^ 2 = 3) _ _
  have M : 8 ∣ n - 3 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp (by push_cast; rw [C]; decide)
  have H : n ≠ 3 := by
    intro H; have T := congrArg (Int.castRingHom (ZMod 7)) H;
    change ((n : ℤ) : ZMod 7) = 3 at T; dsimp [n] at T; push_cast at T
    exact (by decide : ∀ x y : ZMod 7, (1 - 2 * x) ^ 2 - 14 * (1 - 2 * y) ^ 2 ≠ 3) _ _ T
  rw [abs_le] at h; omega

/-- **The first two remainder norm shells over the square root of fourteen.**

Divide $1+\sqrt{14}$ by $2$ in the quadratic integer ring. The two least distinct absolute
remainder norms are $5$ and $11$, with signed norms $-5$ and $11$. In the first shell every
remainder is uniquely a sign times $3+\sqrt{14}$ or $-3+\sqrt{14}$ times an integral power
of $15+4\sqrt{14}$. The second shell has the same description with seeds $5\pm\sqrt{14}$.
Each such remainder determines exactly one quotient.

Source: Keith Conrad, [*Remarks about Euclidean domains*](https://kconrad.math.uconn.edu/blurbs/ringtheory/euclideanrk.pdf#page=9),
Theorem 5.8, p. 9 (failure of norm division). The two orbit classifications are derived here. -/
public theorem square_root_fourteen_first_two_remainder_shells :
    let u : (Zsqrtd 14)ˣ := Units.mkOfMulEqOne ⟨15, 4⟩ ⟨15, -4⟩ (by decide)
    let r : Fin 4 → Zsqrtd 14 := ![⟨3, 1⟩, ⟨-3, 1⟩, ⟨5, 1⟩, ⟨5, -1⟩]
    let rem (q : Zsqrtd 14) := (⟨1, 1⟩ : Zsqrtd 14) - 2 * q
    let orbit (p : Bool × Fin 4 × ℤ) := (if p.1 then -r p.2.1 else r p.2.1) * ↑(u ^ p.2.2)
    (rem (-1)).norm = -5 ∧
      (rem (-2)).norm = 11 ∧
        (∀ q, |(rem q).norm| ≤ 11 ↔ ∃! p, orbit p = rem q) ∧
          (∀ p, (orbit p).norm = if (p.2.1 : ℕ) < 2 then -5 else 11) ∧
            ∀ p, ∃! q, rem q = orbit p := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro q; change _ ↔ ∃! p, F p = _; constructor
    · intro h; exact inj.existsUnique_of_mem_range (sur (smallNorm q h))
    · rintro ⟨⟨s, i, k⟩, H, _⟩; rw [← H]; change |(signed s (reps i) * ↑(u ^ k)).norm| ≤ 11
      rw [Zsqrtd.norm_mul, norms, mul_one]; cases s <;> fin_cases i <;> decide
  · rintro ⟨s, i, k⟩;
    change (signed s (reps i) * ↑(u ^ k)).norm = if (i : ℕ) < 2 then -5 else 11;
    rw [Zsqrtd.norm_mul, norms, mul_one]; cases s <;> fin_cases i <;> decide
  · intro p; let z := F p;
    have N : z.norm = -5 ∨ z.norm = 11 := by
      obtain ⟨s, i, k⟩ := p;
      change (signed s (reps i) * ↑(u ^ k)).norm = _ ∨ _;
      simp only [Zsqrtd.norm_mul, norms, mul_one, z, F]; cases s <;> fin_cases i <;> decide
    have T : (z.re : ZMod 4) ^ 2 - 14 * (z.im : ZMod 4) ^ 2 = 3 := by
      rcases N with N | N <;> have V := congrArg (Int.castRingHom (ZMod 4)) N <;>
        simpa [Zsqrtd.norm_def, pow_two, mul_assoc, show (-5 : ZMod 4) = 3 by decide,
          show (11 : ZMod 4) = 3 by decide] using V
    have O :=
      (by decide : ∀ x y : ZMod 4, x ^ 2 - 14 * y ^ 2 = 3 → x.val % 2 = 1 ∧ y.val % 2 = 1) _ _
        T
    have O₁ := ZMod.val_intCast (n := 4) z.re; have O₂ := ZMod.val_intCast (n := 4) z.im
    let q : R := ⟨(1 - z.re) / 2, (1 - z.im) / 2⟩
    have coords (v : R) :
      ((⟨1, 1⟩ : R) - 2 * v).re = 1 - 2 * v.re ∧ ((⟨1, 1⟩ : R) - 2 * v).im = 1 - 2 * v.im :=
      by simp
    have Q : (⟨1, 1⟩ : R) - 2 * q = z := by
      apply Zsqrtd.ext <;>
        first
        | rw [(coords q).1]; dsimp [q]; omega
        | rw [(coords q).2]; dsimp [q]; omega
    refine ⟨q, Q, ?_⟩; intro y Y; change (⟨1, 1⟩ : R) - 2 * y = z at Y; apply Zsqrtd.ext
    · have X := congrArg Zsqrtd.re (Y.trans Q.symm); rw [(coords _).1, (coords _).1] at X;
      omega
    · have X := congrArg Zsqrtd.im (Y.trans Q.symm); rw [(coords _).2, (coords _).2] at X;
      omega

end MetaMathlibExt
