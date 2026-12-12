/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib

/-! # Power orders in the quadratic field of discriminant minus nineteen -/
namespace MetaMathlibExt
namespace MinusNineteenPowerOrders
noncomputable section
open QuadraticAlgebra
private abbrev O (R : Type*) [CommRing R] :=
  QuadraticAlgebra R (-5) 1

private abbrev t : O ℤ :=
  ω

private def ord {R : Type*} [CommRing R] (z : O R) : Subalgebra R (O R)
    where
  carrier := {u | z.im ∣ u.im}
  algebraMap_mem' _ := by simp
  add_mem' := fun A B ↦ dvd_add A B
  mul_mem' := by
    intro a b A B; change z.im ∣ a.re * b.im + a.im * b.re + 1 * a.im * b.im;
    exact
      dvd_add (dvd_add (dvd_mul_of_dvd_right B _) (dvd_mul_of_dvd_left A _))
        (dvd_mul_of_dvd_right B _)

private lemma porder {R : Type*} [CommRing R] (z : O R) : Algebra.adjoin R { z } = ord z := by
  let B := Algebra.adjoin R { z }; apply le_antisymm
  · apply Algebra.adjoin_le; rw [Set.singleton_subset_iff]; exact dvd_refl _
  · rintro u ⟨v, V⟩;
    have W := B.sub_mem (Algebra.subset_adjoin (Set.mem_singleton z)) (B.algebraMap_mem z.re)
    convert B.add_mem (B.algebraMap_mem u.re) (B.mul_mem (B.algebraMap_mem v) W) using 1;
    apply QuadraticAlgebra.ext <;> simp [V, mul_comm]

private lemma conductor {R : Type*} [CommRing R] (z u : O R) :
    (∀ v : O R, u * v ∈ ord z) ↔ z.im ∣ u.re ∧ z.im ∣ u.im := by
  constructor
  · intro H; have I : z.im ∣ u.im := by have E := H 1; rw [mul_one] at E; exact E
    have E : z.im ∣ u.re + u.im := by
      have V : z.im ∣ (u * (ω : O R)).im := H ω
      change z.im ∣ u.re * 1 + u.im * 0 + 1 * u.im * 1 at V;
      simpa only [mul_one, mul_zero, one_mul, add_zero] using V
    exact ⟨by simpa using dvd_sub E I, I⟩
  · rintro ⟨X, Y⟩ v; change z.im ∣ u.re * v.im + u.im * v.re + 1 * u.im * v.im;
    exact
      dvd_add (dvd_add (dvd_mul_of_dvd_left X _) (dvd_mul_of_dvd_left Y _))
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right Y _) _)

private def red (m : ℕ) : O ℤ →+* O (ZMod m)
    where
  toFun z := ⟨z.re, z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

private lemma rt (m : ℕ) : red m t = ω := by ext <;> simp [red, t]

private lemma ri (m j : ℕ) : ((t ^ j).im : ZMod m) = ((ω : O (ZMod m)) ^ j).im :=
  congrArg im ((map_pow (red m) t j).trans (by rw [rt]))

private lemma imagNZ (m : ℕ) (H : 0 < m) : (t ^ m).im ≠ 0 := by
  let F : O (ZMod 5) →+* ZMod 5 :=
    (QuadraticAlgebra.lift (A := ZMod 5) (a := (-5 : ZMod 5)) (b := 1)
        ⟨1, by decide⟩).toRingHom
  let G : O (ZMod 5) →+* ZMod 5 :=
    (QuadraticAlgebra.lift (A := ZMod 5) (a := (-5 : ZMod 5)) (b := 1)
        ⟨0, by decide⟩).toRingHom
  intro Z;
  have Q : red 5 (t ^ m) = QuadraticAlgebra.C (((t ^ m).re : ℤ) : ZMod 5) :=
    QuadraticAlgebra.ext rfl (by change ((t ^ m).im : ZMod 5) = 0; rw [Z, Int.cast_zero])
  have eq : F (red 5 (t ^ m)) = G (red 5 (t ^ m)) := by
    rw [Q];
    simp [F, G, QuadraticAlgebra.lift]
  rw [map_pow, map_pow, map_pow, rt] at eq; have V : F ω = 1 := by decide +kernel
  have W : G ω = 0 := by decide +kernel
  rw [V, W, zero_pow H.ne', one_pow] at eq; exact (by decide : (1 : ZMod 5) ≠ 0) eq

private lemma rootRank {p d k : ℕ} (_p0 : p ≠ 0) (D : 0 < d) (H : ((ω : O (ZMod p)) ^ d) = 1)
    (E : ∀ i : Fin d, ((ω : O (ZMod p)) ^ i.val).im = 0 ↔ k ∣ i.val) (K : k ∣ d) (m : ℕ) :
    (p : ℤ) ∣ (t ^ m).im ↔ k ∣ m := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ri];
  have Q : (ω : O (ZMod p)) ^ m = ω ^ (m % d) := by
    conv_lhs => rw [← Nat.div_add_mod m d, pow_add, pow_mul, H, one_pow, one_mul]
  rw [Q, E ⟨m % d, Nat.mod_lt _ D⟩]; exact (Nat.mod_modEq ..).dvd_iff K

private lemma oddPart {p : ℕ} [fp : Fact p.Prime] (z : O ℤ) (D : (p : ℤ) ∣ z.im)
    (U : ¬(p : ℤ) ∣ z.re) (h : ℕ) (H : ¬p ∣ h) :
    ∃ b : ℤ, (z ^ h).im = z.im * b ∧ ¬(p : ℤ) ∣ b := by
  let A := ZMod p;
  have V : ((z.im : ℤ) : A) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr D;
  have X : ((z.re : ℤ) : A) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp U
  have T :
    ∀ n : ℕ,
      ∃ v : ℤ,
        (z ^ n).im = z.im * v ∧
          (v : A) = (n : A) * (z.re : A) ^ (n - 1) ∧ ((z ^ n).re : A) = (z.re : A) ^ n :=
    by
    intro n;
    induction n with
    | zero => exact ⟨0, by simp, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨v, I, J, K⟩ := ih; refine ⟨(z ^ n).re + v * z.re + v * z.im, ?_, ?_, ?_⟩
      · rw [pow_succ, im_mul, I]; ring
      · push_cast; rw [V, K, J]; cases n <;> simp [pow_succ]; ring
      · rw [pow_succ, re_mul]; push_cast; rw [K, V]; ring
  obtain ⟨b, I, J, K⟩ := T h; use b, I; intro d;
  have B : ((b : ℤ) : A) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr d; rw [J] at B;
  exact (mul_ne_zero (mt (ZMod.natCast_eq_zero_iff ..).mp H) (pow_ne_zero _ X)) B

private def shell (p n : ℕ) (x : ℤ) :=
  ∃ u : ℤ, x = (p : ℤ) ^ n * u ∧ ¬(p : ℤ) ∣ u

private lemma Hshell {p n : ℕ} [fp : Fact p.Prime] {z : ℤ} (U : shell p n z) :
    z.natAbs.factorization p = n := by
  obtain ⟨u, rfl, D⟩ := U;
  have N : u.natAbs ≠ 0 := by intro h; apply D; rw [Int.natAbs_eq_zero.mp h]; exact dvd_zero _
  have K : ¬p ∣ u.natAbs := by simpa [← Int.natCast_dvd] using D
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
    Nat.factorization_mul (pow_ne_zero _ fp.out.ne_zero) N, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd K, add_zero, fp.out.factorization_pow];
  simp

private lemma grow (p k : ℕ) (P : p = 2 ∨ p = 3) (z : O ℤ) (H : shell p (k + 2) z.im)
    (R : ¬(p : ℤ) ∣ z.re) : shell p (k + 3) (z ^ p).im ∧ ¬(p : ℤ) ∣ (z ^ p).re := by
  obtain ⟨u, Y, U⟩ := H; let d : ℤ := p ^ k * u;
  have B' : z.im = (p : ℤ) ^ 2 * d := by rw [Y, pow_add]; dsimp [d]; ring
  rcases P with rfl | rfl
  · change z.im = 4 * d at B'; constructor
    · refine ⟨u * (z.re + 2 * d), ?_, ?_⟩;
      · simp only [pow_two, im_mul, one_mul, B']; change _ = (2 : ℤ) ^ (k + 3) * _;
        rw [pow_add]; dsimp [d]; ring
      intro D;
      have M : ((u : ZMod 2) * ((z.re : ZMod 2) + 2 * (d : ZMod 2))) = 0 := by
        exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr D
      rw [show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero] at M;
      rcases mul_eq_zero.mp M with A | A <;>
        first
        | exact U ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp A)
        | exact R ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp A)
    · intro D; have V := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr D;
      rw [pow_two, re_mul, B'] at V; push_cast at V; norm_num at V;
      exact
        R
          ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
            (by simpa [show (4 : ZMod 2) = 0 by decide] using V))
  · change z.im = 9 * d at B'; constructor
    · refine ⟨u * (z.re ^ 2 + 9 * z.re * d - 108 * d ^ 2), ?_, ?_⟩;
      · simp only [pow_succ, pow_zero, im_mul, re_mul, B'];
        change _ = (3 : ℤ) ^ (k + 3) * _; rw [pow_add]; dsimp [d]; ring
      intro D;
      have M :
        ((u : ZMod 3) *
            ((z.re : ZMod 3) ^ 2 + 9 * (z.re : ZMod 3) * d - 108 * (d : ZMod 3) ^ 2)) =
          0 :=
        by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr D
      rw [show (9 : ZMod 3) = 0 by decide, show (108 : ZMod 3) = 0 by decide] at M;
      have hU := mt (ZMod.intCast_zmod_eq_zero_iff_dvd u 3).mp U;
      have hR := mt (ZMod.intCast_zmod_eq_zero_iff_dvd z.re 3).mp R;
      exact (mul_ne_zero hU (pow_ne_zero 2 hR)) (by simpa using M)
    · intro D; have V := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr D;
      rw [show z ^ 3 = z * z * z by ring, re_mul, re_mul, im_mul, B'] at V; push_cast at V;
      have M : (z.re : ZMod 3) ^ 3 = 0 := by
        simpa [show (9 : ZMod 3) = 0 by decide, pow_succ] using V
      exact (pow_ne_zero _ (mt (ZMod.intCast_zmod_eq_zero_iff_dvd z.re 3).mp R)) M

private lemma law (p d : ℕ) [fp : Fact p.Prime] (P : p = 2 ∨ p = 3)
    (B : shell p 2 (t ^ d).im ∧ ¬(p : ℤ) ∣ (t ^ d).re) (D : ¬p ∣ d) (m : ℕ) (M : 0 < m)
    (rk : (p : ℤ) ∣ (t ^ m).im ↔ d ∣ m) :
    (t ^ m).im.natAbs.factorization p = if d ∣ m then 2 + m.factorization p else 0 := by
  split_ifs with h
  · obtain ⟨w, W⟩ := h; have w0 : w ≠ 0 := by rintro rfl; simp_all
    obtain ⟨k, u, U, E⟩ := Nat.exists_eq_pow_mul_and_not_dvd w0 p fp.out.ne_one
    have J (k : ℕ) :
      shell p (k + 2) ((t ^ d) ^ (p ^ k)).im ∧ ¬(p : ℤ) ∣ ((t ^ d) ^ (p ^ k)).re := by
      induction k with
      | zero => simpa using B
      | succ k ih => rw [pow_succ, pow_mul]; exact grow p k P _ ih.1 ih.2
    obtain ⟨⟨v, V, L⟩, R⟩ := J k;
    have F : (p : ℤ) ∣ ((t ^ d) ^ (p ^ k)).im :=
      V ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : k + 2 ≠ 0)) _
    obtain ⟨a, A, Q⟩ := oddPart _ F R u U;
    have H : shell p (k + 2) (t ^ m).im := by
      rw [W, E, pow_mul, pow_mul, A, V];
      refine ⟨v * a, by ring, ?_⟩; intro h;
      exact ((Nat.prime_iff_prime_int.mp fp.out).dvd_or_dvd h).elim L Q
    have Hd : d ≠ 0 := by rintro rfl; simp_all
    have Hu : u ≠ 0 := by rintro rfl; simp_all
    rw [Hshell H, W, E]
    simp [Nat.factorization_mul Hd (mul_ne_zero (pow_ne_zero _ fp.out.ne_zero) Hu),
      Nat.factorization_mul (pow_ne_zero _ fp.out.ne_zero) Hu,
      Nat.factorization_eq_zero_of_not_dvd D, Nat.factorization_eq_zero_of_not_dvd U,
      fp.out.factorization_pow, add_comm]
  · apply Nat.factorization_eq_zero_of_not_dvd;
    exact fun D ↦ h (rk.mp (Int.natCast_dvd.mpr D))

private lemma projIndex (z : O ℤ) (n : ℕ) (_N : n ≠ 0) :
    ((Algebra.adjoin ℤ { z }).toSubring.map (red n)).toAddSubgroup.index =
      n.gcd z.im.natAbs := by
  let d := n.gcd z.im.natAbs; have D : d ∣ n := Nat.gcd_dvd_left ..;
  have Y : (d : ℤ) ∣ z.im := Int.natCast_dvd.mpr (Nat.gcd_dvd_right ..);
  let f : O (ZMod n) →+ ZMod d :=
    { toFun := fun u ↦ ZMod.castHom D (ZMod d) u.im, map_zero' := by simp,
      map_add' := by intro a b; exact map_add (ZMod.castHom D (ZMod d)) a.im b.im };
  have sur : Function.Surjective f := by
    intro x;
    obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x; use ⟨0, i⟩;
    exact map_intCast (ZMod.castHom D (ZMod d)) i
  have eq :
    ((ord z).toSubring.map (red n)).toAddSubgroup = (⊥ : AddSubgroup (ZMod d)).comap f := by
    ext u; change (∃ v : O ℤ, v ∈ ord z ∧ red n v = u) ↔ f u = 0; constructor
    · rintro ⟨v, V, rfl⟩; change (ZMod.castHom D (ZMod d)) (v.im : ZMod n) = 0;
      rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact Y.trans V
    · intro h; obtain ⟨a, A⟩ := ZMod.intCast_surjective u.re;
      obtain ⟨b, B⟩ := ZMod.intCast_surjective u.im;
      change ZMod.castHom D (ZMod d) u.im = 0 at h;
      rw [← B, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h; obtain ⟨w, W⟩ := h
      let v := (n : ℤ).gcdB z.im * w;
      have K : (d : ZMod n) = (z.im : ZMod n) * (((n : ℤ).gcdB z.im : ℤ) : ZMod n) := by
        have L := congrArg (Int.castRingHom (ZMod n)) (Int.gcd_eq_gcd_ab (n : ℤ) z.im);
        simpa [Int.gcd_eq_natAbs, d] using L
      use ⟨a, z.im * v⟩, dvd_mul_right ..; apply QuadraticAlgebra.ext; · exact A
      change ((z.im * v : ℤ) : ZMod n) = _; rw [← B, W]; push_cast; rw [K]; dsimp [v];
      push_cast; ring
  rw [porder, eq, AddSubgroup.index_comap_of_surjective _ sur, AddSubgroup.index_bot,
    Nat.card_zmod]

private lemma indexZ (z : O ℤ) :
    (Algebra.adjoin ℤ { z }).toSubring.toAddSubgroup.index = z.im.natAbs := by
  let f : O ℤ →+ ZMod z.im.natAbs :=
    { toFun := fun v ↦ v.im, map_zero' := by simp, map_add' := by intro a b; simp };
  have S : Function.Surjective f := by
    intro y; obtain ⟨v, rfl⟩ := ZMod.intCast_surjective y;
    exact ⟨⟨0, v⟩, rfl⟩
  have U : (ord z).toSubring.toAddSubgroup = (⊥ : AddSubgroup (ZMod z.im.natAbs)).comap f :=
    by
    ext v; change z.im ∣ v.im ↔ (v.im : ZMod z.im.natAbs) = 0;
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natAbs_dvd]
  rw [porder, U, AddSubgroup.index_comap_of_surjective _ S, AddSubgroup.index_bot,
    Nat.card_zmod]

end
end MinusNineteenPowerOrders
open MinusNineteenPowerOrders

/-- **Power-order indices at two and three in discriminant minus nineteen.**

Let $\tau=(1+\sqrt{-19})/2$ and write $\tau^m=A+B\tau$ with $m>0$.
The order it generates has index $|B|$ and conductor $B\mathcal O$ in $\mathcal O=\mathbb Z[\tau]$.
At two the index exponent is zero unless three divides $m$, when it is $2+v_2(m)$.
At three it is zero unless four divides $m$, when it is $2+v_3(m)$. Modulo any positive
integer $N$, the image of the power order has index $\gcd(N,|B|)$.

Source: Paul Pollack, [Arithmetic Beyond Z](https://www.pollack-math.net/Ross2026/ABZ.pdf#page=118),
Ross Program 2026, slides 118–122, gives the quadratic integer ring and its behavior
at two, three and five. The power-order and conductor formulas are derived here. -/
public theorem power_order_indices_at_two_and_three_in_discriminant_minus_nineteen (m : ℕ)
    (M : 0 < m) :
    let O := QuadraticAlgebra ℤ (-5) 1;
    let t : O := QuadraticAlgebra.omega;
    let z := t ^ m;
    let S := Algebra.adjoin ℤ { z };
    let b := z.im
    b ≠ 0 ∧
      S.toSubring.toAddSubgroup.index = b.natAbs ∧
        (∀ u : O, (∀ v : O, u * v ∈ S) ↔ b ∣ u.re ∧ b ∣ u.im) ∧
          b.natAbs.factorization 2 = (if 3 ∣ m then 2 + m.factorization 2 else 0) ∧
            b.natAbs.factorization 3 = (if 4 ∣ m then 2 + m.factorization 3 else 0) ∧
              ∀ n : ℕ,
                n ≠ 0 →
                  ∃ f : O →+* QuadraticAlgebra (ZMod n) (-5) 1,
                    (∀ u : O, (f u).re = (u.re : ZMod n) ∧ (f u).im = (u.im : ZMod n)) ∧
                      (S.toSubring.map f).toAddSubgroup.index = n.gcd b.natAbs := by
  intro O t z S b;
  refine
    ⟨imagNZ m M, indexZ z, ?_, ?_, ?_, fun n N ↦ ⟨red n, fun _ ↦ ⟨rfl, rfl⟩, projIndex z n N⟩⟩
  · intro u; change (∀ v : MinusNineteenPowerOrders.O ℤ, u * v ∈ Algebra.adjoin ℤ { z }) ↔ _;
    rw [porder]; exact conductor z u
  · apply law 2 3 (Or.inl rfl) _ (by decide) m M;
    · exact
        rootRank (p := 2) (d := 3) (k := 3) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide) m
    exact ⟨⟨-1, by decide, by decide⟩, by decide⟩
  · let three : Fact (Nat.Prime 3) := ⟨by decide⟩;
    apply law 3 4 (Or.inr rfl) _ (by decide) m M;
    · exact
        rootRank (p := 3) (d := 8) (k := 4) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide) m
    exact ⟨⟨-1, by decide, by decide⟩, by decide⟩

end MetaMathlibExt
