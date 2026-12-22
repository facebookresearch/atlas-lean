/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

/-! # Conjugate power differences in the field of discriminant minus twenty -/

namespace MetaMathlibExt
open Ideal Finset
private abbrev R :=
  Zsqrtd (-5)

private instance negFiveDomain : NoZeroDivisors R where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y}
    H := by
    have W := congrArg Zsqrtd.norm H; rw [Zsqrtd.norm_mul] at W;
    rcases mul_eq_zero.mp W with h | h <;>
      first
      | exact Or.inl ((Zsqrtd.norm_eq_zero_iff (by decide) x).mp h)
      | exact Or.inr ((Zsqrtd.norm_eq_zero_iff (by decide) y).mp h)

private abbrev a : R :=
  ⟨9, 11⟩

private abbrev b : R :=
  ⟨9, -11⟩

private abbrev c : R :=
  ⟨-262, 99⟩

private abbrev d : R :=
  343

private abbrev s : R :=
  ⟨0, 1⟩

private abbrev P :=
  span ({(2 : R), 1 + s} : Set R)

private abbrev ρ :=
  Zsqrtd.lift (d := (-5)) (R := ZMod 2) ⟨1, by decide⟩

private noncomputable abbrev v (x : R) :=
  padicValInt 2 x.norm

private lemma vMul {x y : R} (X : x ≠ 0) (Y : y ≠ 0) : v (x * y) = v x + v y := by
  rw [v, Zsqrtd.norm_mul,
    padicValInt.mul ((Zsqrtd.norm_eq_zero_iff (by decide) x).not.mpr X)
      ((Zsqrtd.norm_eq_zero_iff (by decide) y).not.mpr Y)]

private lemma vPow {x : R} (X : x ≠ 0) (n : ℕ) : v (x ^ n) = n * v x := by
  induction n with
  | zero => simp [v]
  | succ n ih => rw [pow_succ, vMul (pow_ne_zero _ X) X, ih, Nat.succ_mul]

private lemma parity (x : R) : x ∈ P ↔ (2 : ℤ) ∣ x.re + x.im := by
  rw [Ideal.mem_span_pair]; constructor
  · rintro ⟨u, w, rfl⟩;
    change
      2 ∣
        u.re * 2 + -5 * u.im * 0 + (w.re * 1 + -5 * w.im * 1) +
          (u.re * 0 + u.im * 2 + (w.re * 1 + w.im * 1));
    use u.re + u.im + w.re - 2 * w.im; ring
  · rintro ⟨u, U⟩; use ⟨u - x.im, 0⟩, ⟨x.im, 0⟩;
    apply Zsqrtd.ext <;> simp [s, Zsqrtd.re_mul, Zsqrtd.im_mul]; omega

private lemma normParity (x : R) : (2 : ℤ) ∣ x.norm ↔ (2 : ℤ) ∣ x.re + x.im := by
  have H (z : ℤ) := Int.sq_emod_four z; change 2 ∣ x.re * x.re - (-5) * x.im * x.im ↔ _
  have A := H x.re; have B := H x.im;
  rw [show x.re * x.re - (-5) * x.im * x.im = x.re ^ 2 + 5 * x.im ^ 2 by ring]; omega

private lemma redParity (x : R) : ρ x = 0 ↔ x ∈ P := by
  rw [parity];
  change (x.re : ZMod 2) + x.im * 1 = 0 ↔ _;
  rw [mul_one, ← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd]; rfl

private lemma P2 : P ^ 2 = span {(2 : R)} := by
  rw [pow_two, Ideal.span_pair_mul_span_pair]; apply le_antisymm
  · apply Ideal.span_le.mpr; rintro x (rfl | rfl | rfl | H)
    · exact Ideal.mem_span_singleton.mpr ⟨2, rfl⟩
    · exact Ideal.mem_span_singleton.mpr ⟨1 + s, rfl⟩
    · exact Ideal.mem_span_singleton.mpr ⟨1 + s, by ring⟩
    · obtain rfl := Set.mem_singleton_iff.mp H;
      exact Ideal.mem_span_singleton.mpr ⟨⟨-2, 1⟩, rfl⟩
  · apply Ideal.span_le.mpr; intro x h; obtain rfl := Set.mem_singleton_iff.mp h
    let I := span ({(2 : R) * 2, 2 * (1 + s), (1 + s) * 2, (1 + s) * (1 + s)} : Set R)
    have A : 2 * (1 + s) ∈ I := subset_span (by simp);
    have B : (1 + s) * (1 + s) ∈ I := subset_span (by simp);
    have C : (2 : R) * 2 ∈ I := subset_span (by simp); exact I.sub_mem (I.sub_mem A B) C

private lemma fourNorm (x : R) : (4 : ℤ) ∣ x.norm ↔ (2 : R) ∣ x := by
  change (4 : ℤ) ∣ x.re * x.re - (-5) * x.im * x.im ↔ _; constructor
  · intro H; have A := Int.sq_emod_four x.re; have B := Int.sq_emod_four x.im;
    rw [show x.re * x.re - (-5) * x.im * x.im = x.re ^ 2 + 5 * x.im ^ 2 by ring] at H;
    have E : (2 : ℤ) ∣ x.re ∧ (2 : ℤ) ∣ x.im := by omega
    refine ⟨⟨x.re / 2, x.im / 2⟩, ?_⟩;
    apply Zsqrtd.ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega
  · rintro ⟨z, rfl⟩;
    change
      4 ∣
        (2 * z.re + -5 * 0 * z.im) * (2 * z.re + -5 * 0 * z.im) -
          (-5) * (2 * z.im + 0 * z.re) * (2 * z.im + 0 * z.re);
    exact ⟨z.re ^ 2 + 5 * z.im ^ 2, by ring⟩

private lemma levels (n : ℕ) (x : R) : x ∈ P ^ n ↔ (2 : ℤ) ^ n ∣ x.norm := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp only [pow_one, parity, normParity]
    | n + 2 =>
      rw [pow_add, P2, Ideal.mem_mul_span_singleton]; constructor
      · rintro ⟨z, Z, rfl⟩; rw [Zsqrtd.norm_mul, show (2 : R).norm = 4 by decide, pow_add];
        simpa [pow_two, mul_comm] using
          mul_dvd_mul (ih n (by omega) z |>.mp Z) (dvd_refl (4 : ℤ))
      · intro H;
        have h4 : (4 : ℤ) ∣ x.norm :=
          (show (2 : ℤ) ^ 2 ∣ (2 : ℤ) ^ (n + 2) from pow_dvd_pow _ (by omega)).trans H
        obtain ⟨z, rfl⟩ := (fourNorm x).mp h4;
        refine ⟨z, (ih n (by omega) z).mpr ?_, mul_comm ..⟩;
        rw [Zsqrtd.norm_mul, show (2 : R).norm = 4 by decide, pow_add,
          show (2 : ℤ) ^ 2 = 4 by decide, mul_comm ((2 : ℤ) ^ n),
          Int.mul_dvd_mul_iff_left (by decide : (4 : ℤ) ≠ 0)] at H;
        exact H

private lemma lev {x : R} (X : x ≠ 0) (n : ℕ) : x ∈ P ^ n ↔ n ≤ v x := by
  rw [levels];
  exact
    (padicValInt_dvd_iff n x.norm).trans
      (or_iff_right ((Zsqrtd.norm_eq_zero_iff (by decide) x).not.mpr X))

private lemma redUnit {x : R} (h : ρ x = 1) : x ≠ 0 ∧ v x = 0 := by
  have X : x ≠ 0 := fun z ↦ by simp [z] at h;
  refine ⟨X, ?_⟩; have H : x ∉ P := fun Z ↦ zero_ne_one ((redParity x).mpr Z |>.symm.trans h);
  rw [← pow_one P, lev X] at H; omega

private lemma exactOrd (n : ℕ) (x : R) (M : x ∈ P ^ n) (N : x ∉ P ^ (n + 1)) :
    x ≠ 0 ∧ v x = n := by
  have X : x ≠ 0 := by rintro rfl; exact N (Ideal.zero_mem _)
  refine ⟨X, ?_⟩; rw [lev X] at M N; omega

private lemma powers (h : ℕ) :
    let e := if h = 0 then 1 else if h = 1 then 2 else 2 * h + 2
    c ^ (2 ^ h) - d ^ (2 ^ h) ≠ 0 ∧ v (c ^ (2 ^ h) - d ^ (2 ^ h)) = e := by
  have B (j : ℕ) : d ^ j ≠ 0 ∧ v (d ^ j) = 0 :=
    redUnit (by rw [map_pow, show ρ d = 1 by decide, one_pow])
  have T : (2 : R) ≠ 0 ∧ v (2 : R) = 2 :=
    exactOrd 2 _ ((levels ..).mpr (by decide))
      (fun h ↦ (by decide : ¬(2 : ℤ) ^ 3 ∣ (2 : R).norm) ((levels ..).mp h))
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    match h with
    | 0 =>
      exact
        exactOrd 1 _ ((levels ..).mpr (by decide))
          (fun H ↦
            (by decide : ¬(2 : ℤ) ^ 2 ∣ (c ^ (2 ^ 0) - d ^ (2 ^ 0)).norm) ((levels ..).mp H))
    | 1 =>
      exact
        exactOrd 2 _ ((levels ..).mpr (by decide))
          (fun H ↦
            (by decide : ¬(2 : ℤ) ^ 3 ∣ (c ^ (2 ^ 1) - d ^ (2 ^ 1)).norm) ((levels ..).mp H))
    | 2 =>
      exact
        exactOrd 6 _ ((levels ..).mpr (by decide))
          (fun H ↦
            (by decide : ¬(2 : ℤ) ^ 7 ∣ (c ^ (2 ^ 2) - d ^ (2 ^ 2)).norm) ((levels ..).mp H))
    | j + 3 =>
      let k := 2 ^ (j + 2); let x := c ^ k; let y := d ^ k;
      obtain ⟨nz, V⟩ := ih (j + 2) (by omega); change v (x - y) = 2 * (j + 2) + 2 at V
      have W : v (2 * y) = 2 := by rw [vMul T.1 (B k).1, T.2, (B k).2]
      have H : x - y ∈ P ^ 3 := (lev (x := x - y) nz _).mpr (by omega);
      have Y : (2 * y) ∈ P ^ 2 := (lev (mul_ne_zero T.1 (B k).1) _).mpr W.ge
      have N : 2 * y ∉ P ^ 3 := fun z ↦ by
        have L : 3 ≤ v (2 * y) := (lev (mul_ne_zero T.1 (B k).1) _).mp z; omega
      have E : x + y = (x - y) + 2 * y := by ring
      have J :=
        exactOrd 2 (x + y)
          (E ▸ (P ^ 2).add_mem ((Ideal.pow_le_pow_right (by decide : 2 ≤ 3)) H) Y)
          (fun Z ↦ N (by simpa [E] using (P ^ 3).sub_mem Z H))
      have D : c ^ (2 ^ (j + 3)) - d ^ (2 ^ (j + 3)) = (x - y) * (x + y) := by
        change c ^ (2 ^ ((j + 2) + 1)) - d ^ (2 ^ ((j + 2) + 1)) = _;
        rw [pow_succ, pow_mul, pow_mul]; dsimp [x, y, k]; ring
      rw [D]; refine ⟨mul_ne_zero nz J.1, ?_⟩; rw [vMul nz J.1, V, J.2]; simp; omega

private def excess (h : ℕ) :=
  if h = 0 then 1 else if h = 1 then 2 else 2 * h + 2

private lemma diff (n : ℕ) (N : n ≠ 0) :
    c ^ n - d ^ n ≠ 0 ∧ v (c ^ n - d ^ n) = excess (n.factorization 2) := by
  obtain ⟨h, q, Q, E⟩ := Nat.exists_eq_two_pow_mul_odd N
  have Z : q ≠ 0 := by rintro rfl; exact Q.not_two_dvd_nat (dvd_zero _)
  have V : n.factorization 2 = h := by
    rw [E, Nat.factorization_mul (by positivity) Z, Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd Q.not_two_dvd_nat, add_zero]
  let x := c ^ (2 ^ h); let y := d ^ (2 ^ h);
  let t := ∑ j ∈ Finset.range q, x ^ j * y ^ (q - 1 - j)
  have W : ρ t = 1 := by
    dsimp only [t, x, y];
    simp only [map_sum, map_mul, map_pow, show ρ c = 1 by decide, show ρ d = 1 by decide,
      one_pow, sum_const, card_range, nsmul_eq_mul, mul_one];
    obtain ⟨j, J⟩ := Q; rw [J]; push_cast;
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
  have A := redUnit W; have B := powers h;
  have T : t * (x - y) = c ^ n - d ^ n := by rw [E, pow_mul, pow_mul]; exact geom_sum₂_mul ..
  rw [← T, V]; exact ⟨mul_ne_zero A.1 B.1, by rw [vMul A.1 B.1, A.2, zero_add]; exact B.2⟩

private lemma scaled (n : ℕ) (N : n ≠ 0) :
    a ^ n - b ^ n ≠ 0 ∧ v (a ^ n - b ^ n) = n + excess (n.factorization 2) := by
  have E : (a ^ n - b ^ n) * d ^ n = b ^ n * (c ^ n - d ^ n) := by
    rw [sub_mul, mul_sub, ← mul_pow, ← mul_pow, show a * d = b * c by decide, mul_pow b c]
  have A := diff n N; have B : b ≠ 0 := by decide
  have D := (redUnit (x := d) (by decide));
  have NZ : a ^ n - b ^ n ≠ 0 := by
    intro h; rw [h, zero_mul] at E;
    exact mul_ne_zero (pow_ne_zero _ B) A.1 E.symm
  have vB : v b = 1 :=
    (exactOrd 1 b ((levels ..).mpr (by decide))
        (fun H ↦ (by decide : ¬(2 : ℤ) ^ 2 ∣ b.norm) ((levels ..).mp H))).2
  have J := congrArg v E;
  rw [vMul NZ (pow_ne_zero _ D.1), vMul (pow_ne_zero _ B) A.1, vPow B, vPow D.1, D.2, vB,
    mul_zero, add_zero, mul_one, A.2] at J;
  exact ⟨NZ, J⟩

private lemma ord (k : ℕ) :
    ∃ u : (R ⧸ P ^ k)ˣ,
      u.val * Ideal.Quotient.mk _ d = Ideal.Quotient.mk _ c ∧
        (∀ n : ℕ, n ≠ 0 → (u ^ n = 1 ↔ k ≤ excess (n.factorization 2))) ∧
          orderOf u = 2 ^ (if k ≤ 1 then 0 else if k = 2 then 1 else max 2 ((k - 1) / 2)) := by
  let π := Ideal.Quotient.mk (P ^ k);
  have Q : π (2 ^ k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.pow_mem_pow (Ideal.subset_span (by simp) : (2 : R) ∈ P) _)
  have J : IsCoprime (343 : ℤ) ((2 : ℤ) ^ k) :=
    (show IsCoprime (343 : ℤ) 2 from ⟨1, -171, by decide⟩).pow_right
  have J' := J.map (Int.castRingHom (R ⧸ P ^ k)); simp only [map_pow, map_ofNat] at J';
  rw [map_pow, map_ofNat] at Q; rw [Q, isCoprime_zero_right] at J';
  have DU : IsUnit (π d) := by simpa only [d, map_ofNat] using J'
  have CC : c * star c = d ^ 2 := by decide
  have CU : IsUnit (π c) :=
    isUnit_of_mul_isUnit_left (y := π (star c))
      (by rw [← map_mul, CC, map_pow]; exact DU.pow 2)
  let u := CU.unit / DU.unit;
  have P' : u.val * π d = π c := by
    rw [← DU.unit_spec, ← CU.unit_spec];
    exact congrArg (fun v : (R ⧸ P ^ k)ˣ ↦ v.val) (div_mul_cancel CU.unit DU.unit)
  have test (n : ℕ) (h : n ≠ 0) : u ^ n = 1 ↔ k ≤ excess (n.factorization 2) := by
    have M : (u ^ n).val * (π d) ^ n = (π c) ^ n := by
      rw [Units.val_pow_eq_pow_val, ← mul_pow, P']
    have eq : u ^ n = 1 ↔ π (c ^ n) = π (d ^ n) := by
      rw [map_pow, map_pow, ← M, ← Units.val_inj]; change (u ^ n).val = 1 ↔ _;
      exact
        ⟨fun H ↦ by rw [H, one_mul], fun H ↦
          (DU.pow n).mul_left_inj.mp (H.trans (one_mul _).symm)⟩
    rw [eq, Ideal.Quotient.eq, lev (diff n h).1, (diff n h).2]
  let e := if k ≤ 1 then 0 else if k = 2 then 1 else max 2 ((k - 1) / 2)
  have le (h : ℕ) : k ≤ excess h ↔ e ≤ h := by dsimp [e, excess]; split_ifs <;> omega
  refine
    ⟨u, P', test,
      Nat.dvd_antisymm
        (orderOf_dvd_iff_pow_eq_one.mpr
          ((test _ (by positivity)).mpr
            ((le _).mpr (by rw [Nat.factorization_pow_self Nat.prime_two]))))
        ?_⟩
  have C : orderOf u ≠ 0 := fun h ↦ by
    have W :=
      orderOf_dvd_iff_pow_eq_one.mpr
        ((test (2 ^ e) (by positivity)).mpr
          ((le _).mpr (by rw [Nat.factorization_pow_self Nat.prime_two])));
    rw [h, zero_dvd_iff] at W; exact (by positivity : (2 : ℕ) ^ e ≠ 0) W
  exact
    (Nat.prime_two.pow_dvd_iff_le_factorization C).mpr
      ((le _).mp ((test _ C).mp (pow_orderOf_eq_one _)))

/-- **The exceptional dyadic jump for conjugate powers.**

Put $s^2=-5$, $a=9+11s$, $b=9-11s$ and $P=(2,1+s)$. For positive $n$ put $h=v_2(n)$.
The exponent of $P$ in $a^n-b^n$ is $n+1$ for odd $n$, $n+2$ for $h=1$, and $n+2h+2$
for $h\ge2$. The quotient $a/b=(-262+99s)/343$ has an odd denominator, so gives a unit
modulo every $P^k$. Its order is one for $k\le1$, two for $k=2$, and
$2^{\max(2,\lfloor(k-1)/2\rfloor)}$ thereafter.

Source: Keith Conrad, [Ostrowski for Number Fields](https://kconrad.math.uconn.edu/blurbs/gradnumthy/ostrowskinumbfield.pdf#page=6),
Example 4.3. The conjugate power differences and unit orders are derived here. -/
public theorem minus_five_conjugate_power_dyadic_orders :
    let R := Zsqrtd (-5);
    let P := Ideal.span ({(2 : R), 1 + (⟨0, 1⟩ : R)} : Set R)
    let e (n : ℕ) :=
      let h := n.factorization 2;
      if h = 0 then 1 else if h = 1 then 2 else 2 * h + 2
    (∀ n : ℕ,
        n ≠ 0 → ∀ k : ℕ, ((⟨9, 11⟩ : R) ^ n - (⟨9, -11⟩ : R) ^ n) ∈ P ^ k ↔ k ≤ n + e n) ∧
      (⟨9, 11⟩ : R) * 343 = (⟨9, -11⟩ : R) * (⟨-262, 99⟩ : R) ∧
        ∀ k : ℕ,
          ∃ u : (R ⧸ P ^ k)ˣ,
            u.val * (343 : R ⧸ P ^ k) = Ideal.Quotient.mk _ (⟨-262, 99⟩ : R) ∧
              (∀ n : ℕ, n ≠ 0 → (u ^ n = 1 ↔ k ≤ e n)) ∧
                orderOf u =
                  2 ^ (if k ≤ 1 then 0 else if k = 2 then 1 else max 2 ((k - 1) / 2)) := by
  refine
    ⟨fun n h k ↦ (lev (scaled n h).1 k).trans (by rw [(scaled n h).2]; rfl), by decide, ?_⟩;
  intro k; simpa only [d, excess, c, s, P, map_ofNat] using ord k

end MetaMathlibExt
