/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.QuadraticAlgebra.Int
public import Mathlib.Data.Finset.Card
import Mathlib

/-! # Powers of forty-seven in a quadratic norm form -/
namespace MetaMathlibExt
namespace FortySevenNorms
noncomputable section
open QuadraticAlgebra Finset
private abbrev O :=
  QuadraticAlgebra ℤ (-6) 1

private def lam : O :=
  ⟨-43, 134⟩

private def barL : O :=
  ⟨91, -134⟩

private def c (s : Bool) : O :=
  if s then lam else barL

private def f (x y : ℤ) :=
  x * x + x * y + 6 * y * y

private lemma normEq (z : O) : z.norm = f z.re z.im := by
  rw [QuadraticAlgebra.norm_def];
  unfold f; ring

private lemma product : lam * barL = (47 : O) ^ 3 := by decide +kernel

private lemma normC (s : Bool) : (c s).norm = 47 ^ 3 := by cases s <;> decide +kernel

private lemma prime47 : Prime (47 : ℤ) := by norm_num

private lemma getDiv (x y : ℤ) (h : (47 : ℤ) ^ 3 ∣ f x y) (Y : ¬47 ∣ y) :
    (47 : ℤ) ^ 3 ∣ 134 * x + 43 * y ∨ (47 : ℤ) ^ 3 ∣ 134 * x + 91 * y := by
  have both : (47 : ℤ) ^ 3 ∣ (134 * x + 43 * y) * (134 * x + 91 * y) := by
    obtain ⟨a, A⟩ := h;
    refine ⟨134 ^ 2 * a - y ^ 2, ?_⟩; dsimp [f] at A; linear_combination 134 ^ 2 * A
  by_cases L : 47 ∣ 134 * x + 43 * y
  · have R : ¬47 ∣ 134 * x + 91 * y := by
      intro R; obtain ⟨a, E⟩ := L; obtain ⟨b, Q⟩ := R;
      apply Y; exact ⟨(b - a) - y, by linarith⟩
    left; apply prime47.pow_dvd_of_dvd_mul_left 3 R; simpa [mul_comm] using both
  · exact Or.inr (prime47.pow_dvd_of_dvd_mul_left 3 L both)

private lemma decomp (z : O) (H : (47 : ℤ) ^ 3 ∣ z.norm) :
    (∃ u : O, z = 47 * u) ∨ ∃ s : Bool, ∃ u : O, z = c s * u := by
  let x := z.re; let y := z.im; have N : (47 : ℤ) ^ 3 ∣ f x y := (normEq z) ▸ H
  by_cases Y : 47 ∣ y
  · obtain ⟨b, B⟩ := Y;
    have L : (47 : ℤ) ∣ x * x := by
      obtain ⟨v, V⟩ := N; use 47 ^ 2 * v - x * b - 6 * y * b;
      dsimp [f] at V; linear_combination V - (x + 6 * y) * B
    obtain ⟨a, A⟩ : 47 ∣ x := (prime47.dvd_mul.mp L).elim id id; left; use (⟨a, b⟩ : O);
    apply QuadraticAlgebra.ext
    · change x = 47 * a + (-6) * 0 * b; simpa using A
    · change y = 47 * b + 0 * a + 1 * 0 * b; simpa using B
  · right; rcases getDiv x y N Y with ⟨v, V⟩ | ⟨v, V⟩
    · have C : IsCoprime (47 ^ 3 : ℤ) 134 := by norm_num [Int.isCoprime_iff_gcd_eq_one]
      have D : (47 : ℤ) ^ 3 ∣ 91 * x + 804 * y :=
        C.dvd_of_dvd_mul_left (by use 91 * v + y; linear_combination 91 * V);
      obtain ⟨w, W⟩ := D; use true, (⟨w, -v⟩ : O); apply QuadraticAlgebra.ext
      · change x = (-43) * w + (-6) * 134 * (-v); linarith
      · change y = (-43) * (-v) + 134 * w + 1 * 134 * (-v); linarith
    · have C : IsCoprime (47 ^ 3 : ℤ) 134 := by norm_num [Int.isCoprime_iff_gcd_eq_one]
      have D : (47 : ℤ) ^ 3 ∣ -43 * x - 804 * y :=
        C.dvd_of_dvd_mul_left (by use -43 * v - y; linear_combination -43 * V);
      obtain ⟨w, W⟩ := D; use false, (⟨w, v⟩ : O); apply QuadraticAlgebra.ext
      · change x = 91 * w + (-6) * (-134) * v; linarith
      · change y = 91 * v + (-134) * w + 1 * (-134) * v; linarith

private def signed (t : Bool) (z : O) : O :=
  if t then z else -z

private def elem (a b : ℕ) (s t : Bool) : O :=
  signed t (47 ^ a * (c s) ^ b)

private lemma normElem (a b : ℕ) (s t : Bool) : (elem a b s t).norm = 47 ^ (2 * a + 3 * b) := by
  have h : QuadraticAlgebra.norm (47 : O) = 47 ^ 2 := by decide +kernel
  cases t <;> dsimp [elem, signed] <;>
    simp [map_mul, map_pow, normC, h, pow_add, pow_mul, QuadraticAlgebra.norm_neg]

private lemma small (z : O) (k : ℕ) (K : k ≤ 2) (H : z.norm = 47 ^ k) :
    ∃ a b : ℕ, ∃ s t : Bool, 2 * a + 3 * b = k ∧ z = elem a b s t := by
  let x := z.re; let y := z.im; have N : f x y = 47 ^ k := (normEq z).symm.trans H;
  have sq : (2 * x + y) ^ 2 + 23 * y ^ 2 = 4 * 47 ^ k := by
    dsimp [f] at N;
    linear_combination 4 * N
  have B : 47 ^ k ≤ (2209 : ℤ) := by interval_cases k <;> norm_num
  have lo : -19 ≤ y := by
    by_contra! V; have W : 20 ≤ -y := by omega
    nlinarith [mul_le_mul W W (by norm_num) (by omega), sq_nonneg (2 * x + y)]
  have hi : y ≤ 19 := by
    by_contra! V; have W : 20 ≤ y := by omega
    nlinarith [mul_le_mul W W (by norm_num) (by omega), sq_nonneg (2 * x + y)]
  have P :
    ∀ k : Fin 3,
      ∀ j : Fin 39,
        ∀ u : Fin 189,
          (u.val : ℤ) ^ 2 + 23 * ((j.val : ℤ) - 19) ^ 2 = 4 * (47 : ℤ) ^ k.val →
            (j.val = 19 ∧ (k.val = 0 ∧ u.val = 2 ∨ k.val = 2 ∧ u.val = 94)) :=
    by decide +kernel
  have hX : -(94 : ℤ) ≤ 2 * x + y ∧ 2 * x + y ≤ 94 := by
    constructor <;>
      nlinarith [sq_nonneg y, sq_nonneg (2 * x + y + 95), sq_nonneg (2 * x + y - 95)]
  have X : Int.natAbs (2 * x + y) ≤ 94 := by omega
  let k0 : Fin 3 := ⟨k, by omega⟩; let j : Fin 39 := ⟨(y + 19).toNat, by omega⟩;
  let w : Fin 189 := ⟨(2 * x + y).natAbs, by omega⟩
  have J : (j.val : ℤ) - 19 = y := by dsimp only [j]; omega
  have A : (w.val : ℤ) ^ 2 = (2 * x + y) ^ 2 := by dsimp [w]; simp [sq_abs]
  have R := P k0 j w (by rw [J, A]; exact sq); have Y : y = 0 := by have r := R.1; omega
  rcases R.2 with ⟨d, W⟩ | ⟨d, W⟩
  · change k = 0 at d; subst k; use 0, 0, true, decide (x = 1); constructor; · rfl
    have W' : (2 * x + y).natAbs = 2 := W; have q : x = 1 ∨ x = -1 := by omega
    rcases q with q | q <;> apply QuadraticAlgebra.ext <;>
      simpa [elem, signed, q] using
        (by
          first
          | exact q
          | exact Y)
  · change k = 2 at d; subst k; use 1, 0, true, decide (x = 47); constructor; · rfl
    have W' : (2 * x + y).natAbs = 94 := W; have q : x = 47 ∨ x = -47 := by omega
    rcases q with q | q <;> apply QuadraticAlgebra.ext <;>
      simpa [elem, signed, q] using
        (by
          first
          | exact q
          | exact Y)

private lemma scMul (a : O) (s : Bool) (b : O) : a * signed s b = signed s (a * b) := by
  cases s <;> simp [signed]

private lemma factorAll (k : ℕ) (z : O) (E : z.norm = 47 ^ k) :
    ∃ a b : ℕ, ∃ s t : Bool, 2 * a + 3 * b = k ∧ z = elem a b s t := by
  induction k using Nat.strong_induction_on generalizing z with
  | ind k ih =>
    by_cases K : k ≤ 2; · exact small z k K E
    have H : (47 : ℤ) ^ 3 ∣ z.norm := by rw [E]; exact pow_dvd_pow _ (by omega)
    rcases decomp z H with ⟨w, rfl⟩ | ⟨s, w, rfl⟩
    · have N : w.norm = 47 ^ (k - 2) := by
        rw [map_mul, show QuadraticAlgebra.norm (47 : O) = (47 : ℤ) ^ 2 by decide +kernel,
          show k = 2 + (k - 2) by omega, pow_add] at E;
        linarith
      obtain ⟨a, b, r, t, T, rfl⟩ := ih (k - 2) (by omega) w N; use a + 1, b, r, t;
      refine ⟨by omega, ?_⟩; dsimp [elem]; rw [scMul, pow_succ]; congr 1; ring
    · have N : w.norm = 47 ^ (k - 3) := by
        rw [map_mul, normC, show k = 3 + (k - 3) by omega, pow_add] at E; linarith
      obtain ⟨a, b, r, t, T, rfl⟩ := ih (k - 3) (by omega) w N; by_cases eq : s = r
      · subst s; use a, b + 1, r, t; refine ⟨by omega, ?_⟩; dsimp [elem];
        rw [scMul, pow_succ]; congr 1; ring
      · cases b with
        | zero =>
          use a, 1, s, t; refine ⟨by omega, ?_⟩; dsimp [elem]
          rw [scMul, pow_zero, pow_one, mul_one, mul_comm]
        | succ
          b =>
          have Q : c s * c r = (47 : O) ^ 3 := by
            cases s <;> cases r <;>
              first
              | contradiction
              | exact product
          use a + 3, b, r, t; refine ⟨by omega, ?_⟩; unfold elem;
          rw [scMul, pow_add (47 : O) a 3, pow_succ (c r) b, ← Q]; congr 1; ring

private def red (s : Bool) : O →+* ZMod 47 :=
  ((QuadraticAlgebra.lift (R := ℤ) (a := (-6 : ℤ)) (b := 1))
      ⟨if s then 14 else 34, by cases s <;> decide +kernel⟩).toRingHom

private lemma redC (s : Bool) : (red s (c s) = 0) ∧ red (!s) (c s) ≠ 0 := by
  cases s <;> decide +kernel

private lemma redS (s t : Bool) (x : O) :
    red s (signed t x) = if t then red s x else -red s x := by cases t <;> simp [signed]

private lemma good (b : ℕ) (s t : Bool) : red (!s) (signed t ((c s) ^ b)) ≠ 0 := by
  let fp : Fact (Nat.Prime 47) := ⟨by decide⟩
  rw [redS, map_pow]; cases t <;> simp [pow_ne_zero b (redC s).2]

private lemma inj47 (a : ℕ) : Function.Injective (fun z : O ↦ (47 : O) ^ a * z) := by
  have E : (47 : O) ^ a = algebraMap ℤ O ((47 : ℤ) ^ a) := by rw [map_pow]; rfl
  intro x y h; rw [E] at h; apply QuadraticAlgebra.ext
  · have H := congrArg QuadraticAlgebra.re h;
    change 47 ^ a * x.re + (-6) * 0 * x.im = 47 ^ a * y.re + (-6) * 0 * y.im at H;
    simp only [mul_zero, zero_mul, add_zero] at H; exact mul_left_cancel₀ (by positivity) H
  · have H := congrArg QuadraticAlgebra.im h;
    change
      47 ^ a * x.im + 0 * x.re + 1 * 0 * x.im = 47 ^ a * y.im + 0 * y.re + 1 * 0 * y.im at H;
    simp only [mul_zero, zero_mul, add_zero] at H; exact mul_left_cancel₀ (by positivity) H

private lemma noLt {a b d e : ℕ} {s t r v : Bool} (h : elem a b s t = elem d e r v)
    (L : a < d) : False := by
  have D : d = a + (d - a) := by omega
  unfold elem at h; rw [← scMul, ← scMul, D, pow_add, mul_assoc] at h; have H := inj47 a h;
  have V := congrArg (red (!s)) H;
  rw [map_mul, map_pow, map_ofNat, show (47 : ZMod 47) = 0 by decide,
    zero_pow (by omega : d - a ≠ 0), zero_mul] at V;
  exact good b s t V

private lemma signInj (t v : Bool) (x : O) (N : x.norm ≠ 0) (H : signed t x = signed v x) :
    t = v := by
  by_contra ne;
  have Q : x = -x := by
    cases t <;> cases v <;>
      first
      | contradiction
      | exact H
      | exact H.symm
  have A := congrArg QuadraticAlgebra.re Q; have B := congrArg QuadraticAlgebra.im Q;
  change x.re = -x.re at A; change x.im = -x.im at B; apply N; rw [normEq]; dsimp [f];
  rw [show x.re = 0 by omega, show x.im = 0 by omega]; norm_num

private lemma unique {a b d e k : ℕ} {s t r v : Bool} (K : 2 * a + 3 * b = k)
    (L : 2 * d + 3 * e = k) (Sb : b = 0 → s = true) (Se : e = 0 → r = true)
    (H : elem a b s t = elem d e r v) : a = d ∧ b = e ∧ s = r ∧ t = v := by
  have eq : a = d :=
    le_antisymm (le_of_not_gt fun h ↦ noLt H.symm h) (le_of_not_gt fun h ↦ noLt H h);
  subst d; have eq : b = e := by omega
  subst e; unfold elem at H; rw [← scMul, ← scMul] at H; have F := inj47 a H
  have Z : s = r := by
    by_cases B : b = 0; · exact (Sb B).trans (Se B).symm
    by_contra ne; have other : (!s) = r := by cases s <;> cases r <;> simp_all
    have T := good b s t; rw [F, other, redS, map_pow, (redC r).1, zero_pow B] at T;
    cases v <;> simp at T
  subst r; refine ⟨rfl, rfl, rfl, signInj _ _ _ ?_ F⟩; rw [map_pow, normC]; positivity

private def allowed (k : ℕ) : Finset ℕ :=
  (range (k + 1)).filter (fun b ↦ 3 * b ≤ k ∧ (k - 3 * b) % 2 = 0)

private def signs (b : ℕ) : Finset Bool :=
  if b = 0 then { true } else univ

private abbrev codes (k : ℕ) :=
  (b : ↥(allowed k)) × (↥(signs b.val) × Bool)

private def encode (k : ℕ) : codes k ≃ { z : O // z.norm = 47 ^ k } := by
  classical
  have spec {b : ℕ} (h : b ∈ allowed k) : 2 * ((k - 3 * b) / 2) + 3 * b = k := by
    obtain ⟨_, B, C⟩ := mem_filter.mp h; omega
  let g (u : codes k) : { z : O // z.norm = 47 ^ k } :=
    ⟨elem ((k - 3 * u.1.val) / 2) u.1.val u.2.1.val u.2.2,
      (normElem ..).trans (congrArg (fun i : ℕ ↦ (47 : ℤ) ^ i) (spec u.1.prop))⟩
  apply Equiv.ofBijective g; constructor
  · rintro ⟨⟨b, B⟩, ⟨s, S⟩, t⟩ ⟨⟨e, E⟩, ⟨r, R⟩, v⟩ h;
    obtain ⟨_, be, sr, tv⟩ :=
      unique (spec B) (spec E) (fun z ↦ by simpa [signs, z] using S)
        (fun z ↦ by simpa [signs, z] using R) (congrArg Subtype.val h);
    subst e; change s = r at sr; change t = v at tv; subst r; subst v; rfl
  · rintro ⟨z, Z⟩; obtain ⟨a, b, s, t, T, rfl⟩ := factorAll k z Z;
    have B : b ∈ allowed k := mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega⟩;
    let r := if b = 0 then true else s;
    have R : r ∈ signs b := by by_cases h : b = 0 <;> simp [signs, r, h]
    use ⟨⟨b, B⟩, ⟨r, R⟩, t⟩; apply Subtype.ext; change elem _ _ _ _ = _;
    rw [show (k - 3 * b) / 2 = a by omega]; by_cases h : b = 0 <;> simp [elem, r, h]

private lemma count (k : ℕ) :
    Nat.card { z : O // z.norm = 47 ^ k } =
      (if k % 2 = 0 then 2 else 0) + 4 * ((allowed k).erase 0).card := by
  classical
  rw [← Nat.card_congr (encode k), Nat.card_eq_fintype_card, Fintype.card_sigma];
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe];
  rw [← Finset.sum_subtype (allowed k) (fun _ ↦ Iff.rfl) (fun b ↦ (signs b).card * 2)];
  have E (b : ℕ) : (signs b).card * 2 = (if b = 0 then 2 else 4) := by
    by_cases h : b = 0 <;> simp [signs, h]
  simp_rw [E]; rw [Finset.sum_ite];
  have eq : (allowed k).filter (fun b ↦ b ≠ 0) = (allowed k).erase 0 := by
    ext;
    simp [and_comm]
  rw [eq]; have D : 0 ∈ allowed k ↔ k % 2 = 0 := by simp [allowed]
  have F : (allowed k).filter (fun b ↦ b = 0) = if k % 2 = 0 then {0} else ∅ := by
    ext a; by_cases h : a = 0; · subst a; by_cases K : k % 2 = 0 <;> simp [K, D]
    by_cases K : k % 2 = 0 <;> simp [K, h]
  rw [F]; by_cases h : k % 2 = 0 <;> simp [h, mul_comm]

private def delta : O :=
  ⟨-14, 1⟩

private def P : Ideal O :=
  Ideal.span ({ 47, delta } : Set O)

private lemma cube : P ^ 3 = Ideal.span { lam } := by
  let S : Set O := { 47, delta }; change (Ideal.span S) ^ 3 = _; apply le_antisymm
  · rw [pow_succ, pow_two, Ideal.span_mul_span, Ideal.span_mul_span, Ideal.span_le];
    rintro z ⟨u, ⟨v, hv, w, hw, rfl⟩, x, hx, rfl⟩; apply Ideal.mem_span_singleton.mpr;
    change v = 47 ∨ v = delta at hv; change w = 47 ∨ w = delta at hw;
    change x = 47 ∨ x = delta at hx;
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases hx with rfl | rfl <;>
      first
      | exact ⟨⟨91, -134⟩, by decide +kernel⟩
      | exact ⟨⟨-10, 39⟩, by decide +kernel⟩
      | exact ⟨⟨-2, -11⟩, by decide +kernel⟩
      | exact ⟨⟨2, 3⟩, by decide +kernel⟩
  · apply Ideal.span_le.mpr; rintro x (rfl : x = lam);
    have A : (47 : O) ∈ Ideal.span S := Ideal.subset_span (Or.inl rfl);
    have B : delta ∈ Ideal.span S := Ideal.subset_span (Or.inr rfl);
    have triple {x y z : O} (X : x ∈ Ideal.span S) (Y : y ∈ Ideal.span S)
      (Z : z ∈ Ideal.span S) : x * y * z ∈ (Ideal.span S) ^ 3 := by
      rw [pow_succ, pow_two];
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul X Y) Z
    have eq :
      lam =
        (-321 : O) * (47 * 47 * 47) + (-1608 : O) * (47 * 47 * delta) +
          6566 * (delta * delta * delta) :=
      by decide +kernel
    rw [eq];
    exact
      add_mem
        (add_mem (Ideal.mul_mem_left _ _ (triple A A A))
          (Ideal.mul_mem_left _ _ (triple A A B)))
        (Ideal.mul_mem_left _ _ (triple B B B))

private lemma evalRed (s : Bool) (z : O) :
    red s z = (z.re : ZMod 47) + (z.im : ZMod 47) * (if s then 14 else 34) := by
  simp [red, QuadraticAlgebra.lift_apply_apply, Algebra.smul_def]

private lemma maximal : P.IsMaximal := by
  let fp : Fact (Nat.Prime 47) := ⟨by decide⟩;
  have e : P = RingHom.ker (red true) := by
    apply le_antisymm
    · apply Ideal.span_le.mpr; intro x h; rcases h with rfl | h;
      · exact (by decide +kernel : red true 47 = 0)
      change x = delta at h; subst x; exact (by decide +kernel : red true delta = 0)
    · intro z h; change red true z = 0 at h; rw [evalRed] at h;
      have T : (47 : ℤ) ∣ z.re + 14 * z.im :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by push_cast; simpa [mul_comm] using h);
      obtain ⟨a, A⟩ := T;
      have eq : z = (algebraMap ℤ O a) * 47 + (algebraMap ℤ O z.im) * delta := by
        apply QuadraticAlgebra.ext <;> dsimp [delta] <;> linarith
      rw [eq]; apply add_mem; · apply Ideal.mul_mem_left; exact Ideal.subset_span (Or.inl rfl)
      apply Ideal.mul_mem_left; exact Ideal.subset_span (Or.inr rfl)
  rw [e]; apply RingHom.ker_isMaximal_of_surjective; intro x; use (x.val : O);
  rw [map_natCast, ZMod.natCast_zmod_val]

private lemma noPrincipal : ¬∃ z : O, P = Ideal.span { z } := by
  have D : Fact (¬IsSquare (QuadraticAlgebra.discr (-6 : ℤ) 1)) :=
    ⟨by rintro ⟨x, X⟩; norm_num [QuadraticAlgebra.discr_def] at X; nlinarith [sq_nonneg x]⟩
  rintro ⟨z, H⟩; have C := cube;
  rw [H, Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton] at C;
  have N := Int.associated_iff_natAbs.mp (C.map QuadraticAlgebra.norm);
  rw [map_pow, Int.natAbs_pow, show lam.norm = (47 : ℤ) ^ 3 by decide +kernel] at N;
  have a : z.norm.natAbs = 47 := (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp (by simpa using N);
  have pos : 0 ≤ z.norm := by
    rw [normEq]; dsimp [f];
    nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]
  have F : z.norm = 47 ^ 1 := by omega
  obtain ⟨a, b, _, _, k, _⟩ := factorAll 1 z F; omega

end
end FortySevenNorms
open FortySevenNorms QuadraticAlgebra Finset

/-- **Forty-seven-primary norms in the quadratic order of discriminant minus twenty-three.**

Let $\omega=(1+\sqrt{-23})/2$ and $\lambda=-43+134\omega$. For $k\ge0$, each element of
$\mathbb Z[\omega]$ with norm $47^k$ is a signed power $47^a$ if $2a=k$, or one of
$\pm47^a\lambda^b$ and $\pm47^a\bar\lambda^b$ with $b\ge1$ and $2a+3b=k$.
All these choices are distinct. Equivalently, the number of integer solutions of
$x^2+xy+6y^2=47^k$ is two if $k$ is even and zero otherwise, plus four for each
positive $b$ with $3b\le k$ and $k-3b$ even. The two roots of the defining polynomial
modulo 47 are 14 and 34. The prime ideal generated by 47 and $\omega-14$ is not principal,
but its cube is generated by $\lambda$.

Source: H. W. Lenstra, Jr., [Euclidean number fields 1](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1979a/art.pdf#page=7),
Mathematical Intelligencer 2 (1979), pp. 12–13, discusses Kummer’s norm obstruction
at 47 in the cyclotomic field of conductor 23. The power classification here is derived
for its quadratic subfield. -/
public theorem forty_seven_primary_norms_for_discriminant_minus_twenty_three (k : ℕ) :
    let A := QuadraticAlgebra ℤ (-6) 1;
    let l₀ : A := ⟨-43, 134⟩;
    let l₁ : A := ⟨91, -134⟩;
    let I : Ideal A := Ideal.span ({47, ⟨-14, 1⟩} : Set A)
    let term (a b : ℕ) (s t : Bool) : A :=
      let u := (47 : A) ^ a * (if s then l₀ else l₁) ^ b;
      if t then u else -u
    (∀ z : A,
        z.norm = 47 ^ k ↔ ∃ a b : ℕ, ∃ s t : Bool, 2 * a + 3 * b = k ∧ z = term a b s t) ∧
      (∀ a b d e : ℕ,
          ∀ s t r v : Bool,
            2 * a + 3 * b = k →
              2 * d + 3 * e = k →
                (b = 0 → s = true) →
                  (e = 0 → r = true) →
                    term a b s t = term d e r v → a = d ∧ b = e ∧ s = r ∧ t = v) ∧
        Nat.card { xy : ℤ × ℤ // xy.1 ^ 2 + xy.1 * xy.2 + 6 * xy.2 ^ 2 = 47 ^ k } =
            (if k % 2 = 0 then 2 else 0) +
              4 *
                (((range (k + 1)).filter (fun b ↦ 3 * b ≤ k ∧ (k - 3 * b) % 2 = 0)).erase
                    0).card ∧
          (∀ i : ZMod 47, i ^ 2 - i + 6 = 0 ↔ i = 14 ∨ i = 34) ∧
            I.IsMaximal ∧ (¬∃ z : A, I = Ideal.span { z }) ∧ I ^ 3 = Ideal.span { l₀ } := by
  intro A l b I term;
  refine
    ⟨fun z ↦ ⟨factorAll k z, ?_⟩, fun _ _ _ _ _ _ _ _ ↦ unique, ?_, by decide +kernel,
      maximal, noPrincipal, cube⟩
  · rintro ⟨a, b, s, t, H, rfl⟩; exact (normElem a b s t).trans (H ▸ rfl)
  · have E :
      { xy : ℤ × ℤ // xy.1 ^ 2 + xy.1 * xy.2 + 6 * xy.2 ^ 2 = 47 ^ k } ≃
        { z : O // z.norm = 47 ^ k } :=
      (QuadraticAlgebra.equivProd (-6 : ℤ) 1).symm.subtypeEquiv
        (fun x ↦ by
          rw [normEq];
          change
            x.1 ^ 2 + x.1 * x.2 + 6 * x.2 ^ 2 = 47 ^ k ↔
              x.1 * x.1 + x.1 * x.2 + 6 * x.2 * x.2 = 47 ^ k;
          ring_nf)
    exact (Nat.card_congr E).trans (count k)

end MetaMathlibExt
