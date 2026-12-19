/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-! # Periods of last-digit affine multipliers at odd prime powers -/

namespace MetaMathlibExt
open Function Nat
private abbrev N (p k : ℕ) :=
  p ^ (k + 2)

private abbrev Q (p k : ℕ) :=
  p ^ (k + 1)

private def aff {p k : ℕ} (m : ZMod p) (b : ZMod (N p k)) (x : ZMod (N p k)) :=
  (1 + (Q p k : ℕ) * ((m.val : ℕ) : ZMod (N p k))) * x + b

private lemma nilpot (p k : ℕ) : ((Q p k : ℕ) : ZMod (N p k)) ^ 2 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]; dsimp [Q, N]; rw [← pow_mul];
  exact pow_dvd_pow _ (by omega)

private lemma mulZero {R : Type*} [CommRing R] {v : R} (h : v ^ 2 = 0) : IsUnit (1 + v) := by
  apply isUnit_iff_exists_inv.mpr; use 1 - v; linear_combination -h

private lemma iter {R : Type*} [CommRing R] (h b x : R) (H : h ^ 2 = 0) (n : ℕ) :
    (fun x ↦ (1 + h) * x + b)^[n] x =
      x + (n : R) * (h * x + b) + (n.choose 2 : R) * h * (h * x + b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, Nat.cast_succ];
    linear_combination ((n.choose 2 : R) * (h * x + b)) * H

private lemma period {p k : ℕ} (P : p.Prime) (odd : p ≠ 2) (m : ZMod p) (b x : ZMod (N p k)) :
    minimalPeriod (aff m b) x = addOrderOf (((Q p k : ℕ) : ZMod (N p k)) * m.val * x + b) := by
  let h : ZMod (N p k) := (Q p k : ℕ) * m.val; let D := h * x + b
  have H : h ^ 2 = 0 := by dsimp [h]; rw [mul_pow, nilpot, zero_mul]
  have unit : IsUnit (2 : ZMod (N p k)) :=
    (ZMod.isUnit_iff_coprime 2 _).mpr
      (Nat.Coprime.pow_right _ (Nat.coprime_primes (by decide) P |>.mpr odd.symm))
  have iff' (n : ℕ) : Function.IsPeriodicPt (aff m b) n x ↔ n • D = 0 := by
    change _^[n] x = x ↔ _;
    rw [show aff m b = (fun x ↦ (1 + h) * x + b) from rfl, iter _ _ _ H];
    change x + (n : ZMod (N p k)) * D + ((n.choose 2 : ℕ) : ZMod (N p k)) * h * D = x ↔ _
    have form :
      (2 : ZMod (N p k)) *
          ((n : ZMod (N p k)) * D + ((n.choose 2 : ℕ) : ZMod (N p k)) * h * D) =
        (n : ZMod (N p k)) * D * (2 + ((n : ZMod (N p k)) - 1) * h) := by
      have coef : ∀ j : ℕ, (2 : ℤ) * (j.choose 2) = j * ((j : ℤ) - 1) := by
        intro j;
        induction j with
        | zero => simp
        | succ j ih =>
          rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, Nat.cast_succ];
          linear_combination ih
      have C := congrArg (Int.cast : ℤ → ZMod (N p k)) (coef n); push_cast at C;
      linear_combination h * D * C
    have U : IsUnit (2 + ((n : ZMod (N p k)) - 1) * h) := by
      apply IsNilpotent.isUnit_add_left_of_commute _ unit (Commute.all ..)
      exact ⟨2, by rw [mul_pow, H, mul_zero]⟩
    rw [nsmul_eq_mul]; constructor
    · intro E;
      have Z : (n : ZMod (N p k)) * D + ((n.choose 2 : ℕ) : ZMod (N p k)) * h * D = 0 := by
        linear_combination E
      apply U.mul_right_cancel; rw [← form, Z, mul_zero, zero_mul]
    · intro E; apply add_left_cancel (a := -x); apply unit.mul_left_cancel;
      linear_combination form + (2 + (n - 1) * h) * E
  apply Nat.dvd_antisymm
  · apply (isPeriodicPt_iff_minimalPeriod_dvd.mp ((iff' _).mpr (addOrderOf_nsmul_eq_zero D)))
  · exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((iff' _).mp (isPeriodicPt_minimalPeriod _ _))

private lemma unitOfResidue {p k : ℕ} (P : p.Prime) (u : ZMod (p ^ (k + 1)))
    (h : ¬p ∣ u.val) : IsUnit u := by
  let np : NeZero p := ⟨P.ne_zero⟩
  rw [← ZMod.natCast_zmod_val u]; apply (ZMod.isUnit_iff_coprime ..).mpr;
  exact (P.coprime_iff_not_dvd.mpr h).symm.pow_right _

private lemma lifts {a b : ℕ} (A : 0 < a) (B : 0 < b) (u : ZMod a) :
    ({x : ZMod (a * b) | ZMod.castHom (dvd_mul_right a b) (ZMod a) x = u}).ncard = b := by
  let na : NeZero a := ⟨A.ne'⟩; let nab : NeZero (a * b) := ⟨(Nat.mul_pos A B).ne'⟩
  let f (i : Fin b) : ZMod (a * b) := ((u.val + a * i.val : ℕ) : ZMod (a * b))
  have fv (i : Fin b) : (f i).val = u.val + a * i.val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]; have h := u.val_lt;
    have t := Nat.mul_le_mul_left a (show i.val + 1 ≤ b from i.isLt); rw [Nat.mul_succ] at t;
    omega
  have inj : Function.Injective f := by
    intro i j H; have t := congrArg ZMod.val H;
    rw [fv, fv] at t; apply Fin.ext; exact Nat.eq_of_mul_eq_mul_left A (Nat.add_left_cancel t)
  have ran :
    Set.range f = {x : ZMod (a * b) | ZMod.castHom (dvd_mul_right a b) (ZMod a) x = u} := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; change ZMod.castHom _ _ ((u.val + a * i.val : ℕ) : ZMod (a * b)) = u;
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
        ZMod.natCast_zmod_val]
    · intro h; change ZMod.castHom _ _ x = u at h; have E := congrArg ZMod.val h;
      rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.val_natCast] at E
      have bound : x.val / a < b :=
        (Nat.div_lt_iff_lt_mul A).mpr (by simpa only [mul_comm b a] using x.val_lt)
      refine ⟨⟨x.val / a, bound⟩, ZMod.val_injective _ ?_⟩; rw [fv, ← E];
      exact Nat.mod_add_div ..
  rw [← ran, ← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofInjective f inj).symm,
    Nat.card_fin]

private lemma ordUnit {q : ℕ} (a u : ZMod q) (U : IsUnit u) :
    addOrderOf (a * u) = addOrderOf a := by
  have Z (n : ℕ) : n • (a * u) = 0 ↔ n • a = 0 := by
    rw [nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc];
    exact
      ⟨fun e ↦ U.mul_right_cancel (e.trans (zero_mul u).symm), fun e ↦ by rw [e, zero_mul]⟩
  apply Nat.dvd_antisymm <;> apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
  · exact (Z _).mpr (addOrderOf_nsmul_eq_zero _)
  · exact (Z _).mp (addOrderOf_nsmul_eq_zero _)

private lemma divideCount {p : ℕ} (P : p.Prime) {t k : ℕ} (H : t ≤ k) :
    {b : ZMod (p ^ k) | p ^ t ∣ b.val}.ncard = p ^ (k - t) := by
  let nz : NeZero p := ⟨P.ne_zero⟩
  have aux (a b : ℕ) (A : 0 < a) (B : 0 < b) : {x : ZMod (a * b) | a ∣ x.val}.ncard = b := by
    let pos : NeZero (a * b) := ⟨(Nat.mul_pos A B).ne'⟩
    suffices E :
      {x : ZMod (a * b) | a ∣ x.val} =
        {x : ZMod (a * b) | ZMod.castHom (dvd_mul_right a b) (ZMod a) x = 0}
      by rw [E]; exact lifts A B 0
    ext z; change a ∣ z.val ↔ ZMod.castHom _ _ z = 0
    rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff,
      ZMod.natCast_zmod_val]
  have e : p ^ k = p ^ t * p ^ (k - t) := by rw [← pow_add]; congr 1; omega
  conv_lhs => rw [e]; exact aux _ _ (pow_pos P.pos _) (pow_pos P.pos _)

private lemma shellCount {p : ℕ} (P : p.Prime) {t k : ℕ} (T : t < k) :
    {b : ZMod (p ^ k) | p ^ t ∣ b.val ∧ ¬p ^ (t + 1) ∣ b.val}.ncard =
      (p - 1) * p ^ (k - t - 1) := by
  let np : NeZero p := ⟨P.ne_zero⟩
  have D : {b : ZMod (p ^ k) | p ^ (t + 1) ∣ b.val} ⊆ {b | p ^ t ∣ b.val} := fun _ h ↦
    dvd_trans (pow_dvd_pow _ (by omega)) h
  rw [show
      {b : ZMod (p ^ k) | p ^ t ∣ b.val ∧ ¬p ^ (t + 1) ∣ b.val} =
        {b : ZMod (p ^ k) | p ^ t ∣ b.val} \ {b : ZMod (p ^ k) | p ^ (t + 1) ∣ b.val}
      from rfl,
    Set.ncard_sdiff D, divideCount P (by omega), divideCount P (by omega)]
  rw [show k - t = (k - t - 1) + 1 by omega, pow_succ, Nat.sub_mul, one_mul,
    show k - (t + 1) = k - t - 1 by omega];
  simp [mul_comm]

private lemma ordPow {p k t : ℕ} (P : p.Prime) (T : t ≤ k) :
    addOrderOf (((p ^ t : ℕ) : ZMod (p ^ k))) = p ^ (k - t) := by
  rw [ZMod.addOrderOf_coe _ (pow_ne_zero _ P.ne_zero), Nat.gcd_eq_right (pow_dvd_pow _ T),
    Nat.pow_div T P.pos]

private lemma early {p k t : ℕ} (P : p.Prime) (odd : p ≠ 2) (m : ZMod p) (b x : ZMod (N p k))
    (T : t < k + 1) (D : p ^ t ∣ b.val) (U : ¬p ^ (t + 1) ∣ b.val) :
    minimalPeriod (aff m b) x = p ^ (k + 2 - t) := by
  let np : NeZero p := ⟨P.ne_zero⟩; let v := b.val / p ^ t;
  have E : b.val = p ^ t * v := (Nat.mul_div_cancel' D).symm
  have n : ¬p ∣ v := fun h ↦
    U (E ▸ (show p ^ (t + 1) ∣ p ^ t * v by rw [pow_succ]; exact Nat.mul_dvd_mul_left _ h))
  let M := ZMod (N p k); let p' := (p : M); let z : M := (p ^ (k - t) : ℕ) * m.val * x
  have V : IsUnit (v : M) :=
    (ZMod.isUnit_iff_coprime ..).mpr ((P.coprime_iff_not_dvd.mpr n).symm.pow_right _)
  have Np : p' ^ (k + 2) = 0 := by dsimp [p', M, N]; rw [← Nat.cast_pow, ZMod.natCast_self]
  have nil : IsNilpotent (p' * z) := ⟨k + 2, by rw [mul_pow, Np, zero_mul]⟩
  have unit := nil.isUnit_add_left_of_commute V (Commute.all ..)
  have bb : b = (p ^ t : ℕ) * (v : M) := by rw [← Nat.cast_mul, ← E, ZMod.natCast_zmod_val]
  have H : ((Q p k : ℕ) : M) * m.val * x + b = ((p ^ t : ℕ) : M) * ((v : M) + p' * z) := by
    rw [bb]; dsimp [p', z, Q]; push_cast;
    have pow : (p : M) ^ t * ((p : M) * (p : M) ^ (k - t)) = (p : M) ^ (k + 1) := by
      rw [mul_comm (p : M) ((p : M) ^ (k - t)), ← pow_succ, ← pow_add]; congr 1; omega
    linear_combination -(m.val : M) * x * pow
  rw [period P odd, H, ordUnit _ _ unit, ordPow P (by omega)]

private lemma last {p k : ℕ} (P : p.Prime) (odd : p ≠ 2) (m c : ZMod p) (x : ZMod (N p k)) :
    let b : ZMod (N p k) := (Q p k : ℕ) * c.val
    minimalPeriod (aff m b) x = if m * (x.val : ZMod p) + c = 0 then 1 else p := by
  let np : NeZero p := ⟨P.ne_zero⟩; let n := N p k; let D := m.val * x.val + c.val
  intro b; rw [period P odd];
  have eq : ((Q p k : ℕ) : ZMod n) * m.val * x + b = ((Q p k * D : ℕ) : ZMod n) := by
    simp [b, D]; ring
  rw [eq]; by_cases H : p ∣ D
  · have h : m * (x.val : ZMod p) + c = 0 := by
      simpa [D] using (ZMod.natCast_eq_zero_iff D p).mpr H
    simp only [h, ↓reduceIte]; rw [
      (ZMod.natCast_eq_zero_iff (Q p k * D) n).mpr
        (by dsimp [n, N]; rw [pow_succ]; exact Nat.mul_dvd_mul_left _ H),
      addOrderOf_zero]
  · have h : m * (x.val : ZMod p) + c ≠ 0 := fun h ↦
      H ((ZMod.natCast_eq_zero_iff D p).mp (by simpa [D] using h))
    have U : IsUnit ((D : ℕ) : ZMod n) :=
      (ZMod.isUnit_iff_coprime ..).mpr ((P.coprime_iff_not_dvd.mpr H).symm.pow_right _)
    simp only [h, ↓reduceIte]; rw [ Nat.cast_mul, ordUnit _ _ U];
    simpa [Q, N, n] using (ordPow (k := k + 2) (t := k + 1) P (by omega))

private lemma fixedResidue {p k : ℕ} (P : p.Prime) (odd : p ≠ 2) (m c : ZMod p) (M : m ≠ 0) :
    let b : ZMod (N p k) := (Q p k : ℕ) * c.val
    {x : ZMod (N p k) | minimalPeriod (aff m b) x = 1}.ncard = Q p k := by
  let pr : Fact p.Prime := ⟨P⟩; let np : NeZero p := ⟨P.ne_zero⟩; intro b
  have E : N p k = p * Q p k := by dsimp [N, Q]; rw [pow_succ']
  let h : p ∣ N p k := E ▸ dvd_mul_right ..; let j := ZMod.castHom h (ZMod p)
  have C : {x : ZMod (N p k) | minimalPeriod (aff m b) x = 1} = {x | j x = -c / m} := by
    ext x; change minimalPeriod (aff m b) x = 1 ↔ _; rw [last P odd m c x];
    change _ ↔ j x = -c / m
    have B : j x = (x.val : ZMod p) := by
      rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_zmod_val]
    rw [B, eq_div_iff M]; split_ifs with H
    · simp only [true_iff]; linear_combination H
    · simp only [P.ne_one, false_iff]; intro h; apply H; linear_combination h
  have aux (n : ℕ) (e : n = p * Q p k) (h : p ∣ n) (z : ZMod p) :
    {x : ZMod n | ZMod.castHom h (ZMod p) x = z}.ncard = Q p k := by
    subst n;
    exact lifts P.pos (pow_pos P.pos _) z
  rw [C]; exact aux _ E h _

private lemma lastInjection {p k : ℕ} (P : p.Prime) :
    Function.Injective (fun c : ZMod p ↦ ((Q p k * c.val : ℕ) : ZMod (N p k))) := by
  let np : NeZero p := ⟨P.ne_zero⟩; intro a b h
  have small (c : ZMod p) : Q p k * c.val < N p k := by
    change Q p k * c.val < p ^ (k + 2);
    rw [show p ^ (k + 2) = Q p k * p from pow_succ ..];
    exact Nat.mul_lt_mul_of_pos_left c.val_lt (pow_pos P.pos _)
  have eq := congrArg ZMod.val h;
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (small a),
    Nat.mod_eq_of_lt (small b)] at eq;
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (pow_pos P.pos _) eq)

private lemma exhaustion {p k : ℕ} (P : p.Prime) (b : ZMod (N p k)) :
    (∃ t < k + 1, p ^ t ∣ b.val ∧ ¬p ^ (t + 1) ∣ b.val) ∨
      ∃ c : ZMod p, b = ((Q p k * c.val : ℕ) : ZMod (N p k)) := by
  let np : NeZero p := ⟨P.ne_zero⟩
  by_cases h : Q p k ∣ b.val
  · right; obtain ⟨d, D⟩ := h;
    have small : d < p := by
      have B := b.val_lt;
      rw [D, show N p k = Q p k * p from pow_succ ..] at B; exact Nat.lt_of_mul_lt_mul_left B
    use (d : ZMod p);
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt small, ← D, ZMod.natCast_zmod_val]
  · have nz : b.val ≠ 0 := fun e ↦ h (e ▸ dvd_zero _);
    obtain ⟨e, d, H, E⟩ := Nat.exists_eq_pow_mul_and_not_dvd nz p P.ne_one
    have B : e < k + 1 := by by_contra! B; exact h ((pow_dvd_pow p B).trans ⟨d, E⟩)
    left; refine ⟨e, B, ⟨d, E⟩, ?_⟩; rw [E, pow_succ]; intro V;
    exact H (Nat.dvd_of_mul_dvd_mul_left (pow_pos P.pos _) V)

open Classical in
/-- **Cycle types of affine permutations with a last-digit multiplier.**
For an odd prime $p$ and $k≥2$, act on the residues modulo $p^k$ by
$x↦(1+p^{k-1}m)x+b$, with $m$ modulo $p$. If $v_p(b)=t<k-1$, every point has period
$p^{k-t}$, so there are $p^t$ cycles. Exactly $(p-1)p^{k-t}$ parameter pairs have this type.
When $b=p^{k-1}c$ and $m≠0$, the fixed points form one class modulo $p$: there are $p^{k-1}$
of them, and the remaining points form $(p-1)p^{k-2}$ cycles of length $p$. There are
$p(p-1)$ such maps. For $m=0$ the other $p-1$ last-digit translations have only $p$-cycles,
and the zero translation is the identity.

Source: K. Conrad, [*Groups of order p³*](https://kconrad.math.uconn.edu/blurbs/grouptheory/groupsp3.pdf),
§3, equations (3.1)–(3.3), p. 3, and Theorem 4.1, pp. 7–8. The cycle counts at all powers
are derived here. -/
public theorem cycle_types_of_prime_power_affine_permutations_with_a_last_digit_multiplier
    (p h : ℕ) (P : p.Prime) (odd : p ≠ 2) :
    let N := p ^ (h + 2);
    let q := p ^ (h + 1);
    let F (m : ZMod p) (b x : ZMod N) := (1 + (q : ZMod N) * m.val) * x + b
    let last (c : ZMod p) := ((q * c.val : ℕ) : ZMod N)
    (∀ m b, Function.Bijective (F m b)) ∧
      Function.Injective (fun a : ZMod p × ZMod N ↦ F a.1 a.2) ∧
        (∀ b : ZMod N,
            (∃ t < h + 1, p ^ t ∣ b.val ∧ ¬p ^ (t + 1) ∣ b.val) ∨ ∃ c, b = last c) ∧
          (∀ t < h + 1,
              (∀ (m : ZMod p) (b x : ZMod N),
                  p ^ t ∣ b.val →
                    ¬p ^ (t + 1) ∣ b.val →
                      Function.minimalPeriod (F m b) x = p ^ (h + 2 - t)) ∧
                {a : ZMod p × ZMod N | p ^ t ∣ a.2.val ∧ ¬p ^ (t + 1) ∣ a.2.val}.ncard =
                  (p - 1) * p ^ (h + 2 - t)) ∧
            (∀ (m c : ZMod p) (x : ZMod N),
                Function.minimalPeriod (F m (last c)) x =
                  if m * (x.val : ZMod p) + c = 0 then 1 else p) ∧
              (∀ m c : ZMod p,
                  m ≠ 0 →
                    {x : ZMod N | F m (last c) x = x}.ncard = q ∧
                      {x : ZMod N | F m (last c) x ≠ x}.ncard = (p - 1) * q) ∧
                {a : ZMod p × ZMod N | a.1 ≠ 0 ∧ ∃ c, a.2 = last c}.ncard = p * (p - 1) ∧
                  {a : ZMod p × ZMod N | a.1 = 0 ∧ ∃ c ≠ 0, a.2 = last c}.ncard = p - 1 ∧
                    F 0 (last 0) = id := by
  classical
  let np : NeZero p := ⟨P.ne_zero⟩; intro n q F l; let R := ZMod n
  have L (c : ZMod p) : l c = (q : R) * c.val := Nat.cast_mul ..
  have inj : Function.Injective l := lastInjection P
  have zero : l 0 = 0 := by simp [l]
  have zeroes : {x : ZMod p | x ≠ 0}.ncard = p - 1 := by
    rw [show {x : ZMod p | x ≠ 0} = Set.univ \ {0} by ext x; simp,
      Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, Set.ncard_singleton, Nat.card_zmod]
  have perm (m : ZMod p) (b : R) : Function.Bijective (F m b) := by
    have un : IsUnit (1 + (q : R) * m.val) := mulZero (by rw [mul_pow, nilpot, zero_mul]);
    obtain ⟨w, W⟩ := un
    constructor
    · intro x y; change _ * x + b = _ * y + b → _; intro h;
      exact (W ▸ w.isUnit).mul_left_cancel (add_right_cancel h)
    · intro x; use (↑(w⁻¹) : R) * (x - b); change _ * (_ * (x - b)) + b = x;
      rw [← W, Units.mul_inv_cancel_left]; ring
  have pairs : Function.Injective (fun a : ZMod p × R ↦ F a.1 a.2) := by
    rintro ⟨m, b⟩ ⟨c, d⟩ H; have Y := congrFun H 0; change _ * 0 + b = _ * 0 + d at Y;
    simp only [mul_zero, zero_add] at Y; subst d
    have X := congrFun H 1; change (1 + _) * 1 + b = (1 + _) * 1 + b at X;
    simp only [mul_one, add_left_cancel_iff, add_right_cancel_iff] at X
    exact Prod.ext (inj ((L m).trans (X.trans (L c).symm))) rfl
  refine ⟨perm, pairs, exhaustion P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t T; refine ⟨fun m b x d u ↦ early P odd m b x T d u, ?_⟩
    rw [show
        {a : ZMod p × R | p ^ t ∣ a.2.val ∧ ¬p ^ (t + 1) ∣ a.2.val} =
          Set.univ ×ˢ {b : R | p ^ t ∣ b.val ∧ ¬p ^ (t + 1) ∣ b.val}
        by ext x; simp]
    rw [Set.ncard_prod, Set.ncard_univ, Nat.card_zmod, shellCount P (by omega)];
    have E : p ^ (h + 2 - t) = p ^ (h + 2 - t - 1) * p := by rw [← pow_succ]; congr 1; omega
    rw [E]; ring
  · intro m c x; rw [L]; exact last P odd m c x
  · intro m c M;
    have E : {x : R | F m (l c) x = x} = {x : R | minimalPeriod (F m (l c)) x = 1} := by
      ext x; change IsFixedPt (F m (l c)) x ↔ minimalPeriod (F m (l c)) x = 1;
      rw [← Nat.dvd_one];
      simpa only [isPeriodicPt_iff_minimalPeriod_dvd] using
        (show IsFixedPt (F m (l c)) x ↔ IsPeriodicPt (F m (l c)) 1 x by simp [IsPeriodicPt])
    have B : {x : R | F m (l c) x = x}.ncard = q := by
      rw [E, L];
      exact fixedResidue P odd m c M
    refine ⟨B, ?_⟩;
    rw [show {x : R | F m (l c) x ≠ x} = Set.univ \ {x : R | F m (l c) x = x} by ext x; simp,
      Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, Nat.card_zmod, B];
    change p ^ (h + 2) - q = _; rw [_root_.pow_succ', Nat.sub_mul, one_mul]
  · have E :
      {a : ZMod p × R | a.1 ≠ 0 ∧ ∃ c, a.2 = l c} = {m : ZMod p | m ≠ 0} ×ˢ Set.range l := by
      ext z; simp [eq_comm]
    rw [E, Set.ncard_prod, zeroes, ← Nat.card_coe_set_eq,
      Nat.card_congr (Equiv.ofInjective l inj).symm, Nat.card_zmod, mul_comm]
  · have E :
      {a : ZMod p × R | a.1 = 0 ∧ ∃ c ≠ 0, a.2 = l c} =
        ({0} : Set (ZMod p)) ×ˢ (l '' {c : ZMod p | c ≠ 0}) :=
      by ext z; simp [eq_comm]
    rw [E, Set.ncard_prod, Set.ncard_singleton, one_mul, Set.ncard_image_of_injective _ inj,
      zeroes]
  · ext x; simp [F, zero]

end MetaMathlibExt
