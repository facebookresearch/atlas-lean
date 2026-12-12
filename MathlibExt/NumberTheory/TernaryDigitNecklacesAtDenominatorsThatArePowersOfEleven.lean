/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.PeriodicExpansion
public import Mathlib.GroupTheory.Index
import Mathlib
import Mathlib.Tactic

/-! # Ternary periods at powers of eleven -/
namespace MetaMathlibExt
namespace ElevenTernary
private instance elevenPrime : Fact (Nat.Prime 11) :=
  ⟨by decide⟩

private instance fivePrime : Fact (Nat.Prime 5) :=
  ⟨by decide⟩

public instance elevenTernaryThreePrime : Fact (Nat.Prime 3) := ⟨by decide⟩
private abbrev q (e : ℕ) :=
  11 ^ (e + 1)

private abbrev K (e : ℕ) :=
  ZMod (q e)

private abbrev U (e : ℕ) :=
  (K e)ˣ

private abbrev R :=
  ℤ_[3]

private def g (e : ℕ) : U e :=
  ZMod.unitOfCoprime 3 ((by decide : Nat.Coprime 3 11).pow_right _)

private abbrev L (e : ℕ) :=
  5 * 11 ^ (e - 1)

private lemma criterion (e k : ℕ) : g e ^ k = 1 ↔ q e ∣ 3 ^ k - 1 := by
  rw [Units.ext_iff];
  change (3 : K e) ^ k = 1 ↔ _;
  have H :=
    (ZMod.natCast_eq_natCast_iff 1 (3 ^ k) (q e)).trans
      (Nat.modEq_iff_dvd' (show 1 ≤ 3 ^ k by exact Nat.one_le_pow _ _ (by decide)));
  simpa [eq_comm] using H

private lemma rootorder (e : ℕ) : orderOf (g e) = L e := by
  have T (k : ℕ) : g e ^ k = 1 ↔ L e ∣ k := by
    rcases eq_or_ne k 0 with rfl | K0; · simp
    have red : q 0 ∣ q e := dvd_pow_self _ (by omega)
    have base : orderOf (g 0) = 5 := orderOf_eq_prime (by decide +kernel) (by decide +kernel)
    by_cases F : 5 ∣ k
    · obtain ⟨m, rfl⟩ := F; have M : m ≠ 0 := by intro h; simp [h] at K0
      have h :=
        Nat.multiplicity_pow_sub_pow (x := 3 ^ 5) (y := 1) (p := 11) (by decide) (by decide)
          (by decide) (by decide) M
      have P : 1 < 3 ^ (5 * m) := Nat.one_lt_pow K0 (by decide);
      rw [← pow_mul, one_pow,
        show multiplicity 11 (3 ^ 5 - 1) = 2
          by
          have lo : 11 ^ 2 ∣ 3 ^ 5 - 1 := by decide
          have hi : ¬11 ^ 3 ∣ 3 ^ 5 - 1 := by decide
          rw [multiplicity_dvd_iff_le (by decide)] at lo hi; omega] at h
      rw [criterion, multiplicity_dvd_iff_le (by omega : 3 ^ (5 * m) - 1 ≠ 0), h];
      change e + 1 ≤ 2 + multiplicity 11 m ↔ 5 * 11 ^ (e - 1) ∣ 5 * m;
      rw [Nat.mul_dvd_mul_iff_left (by decide), multiplicity_dvd_iff_le M]; omega
    · refine iff_of_false (fun h ↦ F ?_) (fun h ↦ F ((dvd_mul_right 5 _).trans h));
      rw [← base, orderOf_dvd_iff_pow_eq_one, criterion];
      exact red.trans ((criterion ..).mp h)
  exact
    Nat.dvd_antisymm (orderOf_dvd_iff_pow_eq_one.mpr ((T _).mpr dvd_rfl))
      ((T _).mp (pow_orderOf_eq_one _))

private abbrev num {e : ℕ} (a : U e) : ℕ :=
  a.val.val

private def after {e : ℕ} (a : U e) (n : ℕ) : U e :=
  a * (g e)⁻¹ ^ n

private abbrev step {e : ℕ} (a : U e) :=
  after a 1

private def digit {e : ℕ} (a : U e) : ℕ :=
  (3 * num (step a) - num a) / q e

private lemma rel {e : ℕ} (a : U e) :
    3 * num (step a) = num a + q e * digit a ∧ digit a < 3 := by
  have E : ((3 * num (step a) : ℕ) : K e) = a.val := by
    push_cast; rw [ZMod.natCast_zmod_val];
    change (g e).val * (a * (g e)⁻¹ ^ 1).val = a.val; rw [pow_one]; simp [mul_left_comm]
  have F : 3 * num (step a) % q e = num a := by
    simpa only [ZMod.val_natCast] using congrArg ZMod.val E
  have T := Nat.mod_add_div (3 * num (step a)) (q e); rw [F] at T;
  have S : 3 * num (step a) < 3 * q e :=
    Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (by decide)
  have J : digit a = (3 * num (step a)) / (q e) := by
    dsimp [digit];
    rw [show 3 * num (step a) - num a = q e * (3 * num (step a) / q e) by omega,
      Nat.mul_div_cancel_left _ (by positivity)]
  rw [J]; exact ⟨T.symm, (Nat.div_lt_iff_lt_mul (by positivity)).mpr S⟩

private noncomputable def den (e : ℕ) : Rˣ :=
  ((show IsUnit ((q e : R)) from by
      rw [show ((q e : ℕ) : R) = (11 : R) ^ (e + 1) by push_cast [q]; rfl]; apply IsUnit.pow;
      apply PadicInt.isUnit_iff.mpr;
      exact
        PadicInt.norm_intCast_eq_one_iff.mpr (by decide +kernel : IsCoprime (11 : ℤ) 3))).unit

private lemma denVal (e : ℕ) : (den e).val = (q e : R) :=
  IsUnit.unit_spec _

private noncomputable def x {e : ℕ} (a : U e) : R :=
  -(num a : R) * ((den e)⁻¹).val

private lemma xr {e : ℕ} (a : U e) : x a * (q e : R) = -(num a : R) := by
  rw [← denVal, x, mul_assoc, Units.inv_mul, mul_one]

private lemma stepRec {e : ℕ} (a : U e) : x a = (digit a : R) + 3 * x (step a) := by
  apply
    mul_right_cancel₀ (b := (q e : R))
      (by exact_mod_cast (pow_ne_zero _ (by decide : 11 ≠ 0)));
  rw [xr, add_mul, mul_assoc, xr]; have h := congrArg (fun n : ℕ ↦ (n : R)) (rel a).1;
  change ((↑(3 * num (step a)) : R)) = ((↑(num a + q e * digit a) : R)) at h;
  push_cast only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at h; linear_combination h

private lemma stream {e : ℕ} (a : U e) (j n : ℕ) :
    (x a).padicDigit (n + j) = (x (after a j)).padicDigit n := by
  induction j generalizing a with
  | zero => simp [after]
  | succ j ih =>
    nth_rw 1 [stepRec a]
    have H :=
      PadicInt.padicDigit_natCast_add_pow_mul (p := 3) (m := 1) (A := digit a)
        (by simpa using (rel a).2) (x (step a)) (n + j);
    rw [pow_one, show 1 + (n + j) = n + (j + 1) by omega] at H; push_cast at H; rw [H, ih];
    simp [after, step, pow_succ', mul_assoc]

private lemma digitAt {e : ℕ} (a : U e) (j : ℕ) : (x a).padicDigit j = digit (after a j) := by
  rw [← Nat.zero_add j]; rw [stream, Nat.zero_add]; generalize after a j = b;
  nth_rw 1 [stepRec b]; let d := digit b;
  have A : ((d : R) + 3 * x (step b)).appr 1 = d := by
    apply PadicInt.appr_eq_of_sub_mem_span (by simpa using (rel b).2);
    rw [Ideal.mem_span_singleton, pow_one]; use x (step b); ring
  change (((d : R) + 3 * x (step b)).appr 1 - ((d : R) + 3 * x (step b)).appr 0) / 3 ^ 0 = d;
  rw [A]; simp [PadicInt.appr]

private lemma inj {e : ℕ} : Function.Injective (x (e := e)) := by
  intro a b H;
  have T := congrArg (· * (q e : R)) H; rw [xr, xr, neg_inj] at T;
  have V : num a = num b := Nat.cast_injective T; apply Units.ext;
  exact ZMod.val_injective _ V

private lemma shift {e : ℕ} (a b : U e) (j : ℕ) :
    (∀ n, (x a).padicDigit (n + j) = (x b).padicDigit n) ↔ after a j = b := by
  simp only [stream]; constructor
  · exact fun h ↦ inj (PadicInt.eq_of_padicDigit_eq h)
  · rintro rfl; intro; rfl

private lemma period {e : ℕ} (a : U e) (j : ℕ) :
    Function.Periodic (x a).padicDigit j ↔ L e ∣ j := by
  rw [Function.Periodic, shift];
  change a * (g e)⁻¹ ^ j = a ↔ _;
  rw [mul_eq_left, ← orderOf_dvd_iff_pow_eq_one, orderOf_inv, rootorder]

private lemma cycles (e : ℕ) :
    Nat.card (U e ⧸ Subgroup.zpowers (g e)) = if e = 0 then 2 else 22 := by
  have h := (Subgroup.zpowers (g e)).card_eq_card_quotient_mul_card_subgroup;
  rw [Nat.card_zpowers, rootorder] at h;
  have E : Nat.card (U e) = (q e).totient := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  rw [E, Nat.totient_prime_pow (by decide : Nat.Prime 11) (by omega)] at h
  cases e with
  | zero => norm_num [L] at h ⊢; omega
  | succ e =>
    simp only [L, Nat.add_sub_cancel, show 11 - 1 = 10 by decide] at h
    simp only [Nat.succ_ne_zero, ite_false]; rw [pow_succ] at h;
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 11 ^ e by positivity); nlinarith

private abbrev pr (t : ℕ) : K (t + 1) →+* K 1 :=
  ZMod.castHom (pow_dvd_pow _ (by omega)) _

private def proj (t : ℕ) : U (t + 1) →* U 1 :=
  Units.map (pr t).toMonoidHom

private lemma reduce (t : ℕ) (a : U (t + 1)) : num (proj t a) = num a % 121 := by
  change ((pr t) a.val).val = _;
  rw [← ZMod.natCast_zmod_val a.val, map_natCast, ZMod.val_natCast]; rfl

private lemma pg (t : ℕ) : proj t (g (t + 1)) = g 1 := by
  apply Units.ext;
  change pr t (3 : K (t + 1)) = 3; exact map_ofNat ..

private lemma pa (t : ℕ) (a : U (t + 1)) (n : ℕ) :
    proj t (after a n) = after (proj t a) (n % 5) := by
  rw [after, map_mul, map_pow, map_inv, pg, after]; congr 1;
  have H := pow_mod_orderOf ((g 1)⁻¹) n; rw [orderOf_inv, rootorder] at H; exact H.symm

private lemma stateinj {e : ℕ} (a : U e) :
    Function.Injective (fun i : Fin (L e) ↦ num (after a i.val)) := by
  intro i j E;
  have T : after a i.val = after a j.val := Units.ext (ZMod.val_injective _ E);
  have h := pow_inj_mod.mp (mul_left_cancel T);
  rw [orderOf_inv, rootorder, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at h;
  exact Fin.ext h

private def lifts (t : ℕ) (a : U (t + 1)) (i : Fin 5 × Fin (11 ^ t)) :=
  num (after (proj t a) i.1.val) + 121 * i.2.val

private lemma liftEquiv (t : ℕ) (a : U (t + 1)) :
    ∃ e : Fin (L (t + 1)) ≃ Fin 5 × Fin (11 ^ t),
      ∀ j, num (after a j.val) = lifts t a (e j) := by
  have qeq : q (t + 1) = 121 * 11 ^ t := by dsimp [q]; rw [pow_succ, pow_succ]; ring
  have lt (j : Fin (L (t + 1))) : num (after a j.val) / 121 < 11 ^ t := by
    rw [Nat.div_lt_iff_lt_mul (by decide), mul_comm, ← qeq]; exact ZMod.val_lt _
  let h (j : Fin (L (t + 1))) : Fin 5 × Fin (11 ^ t) :=
    (⟨j.val % 5, Nat.mod_lt _ (by decide)⟩, ⟨_, lt j⟩)
  have spec (j : Fin (L (t + 1))) : num (after a j.val) = lifts t a (h j) := by
    change _ = num (after (proj t a) (j.val % 5)) + 121 * (num (after a j.val) / 121);
    rw [← pa, reduce, Nat.mod_add_div]
  have bij : Function.Bijective h := by
    rw [Fintype.bijective_iff_injective_and_card];
    refine
      ⟨fun i j H ↦
        stateinj a
          (by change num (after a i.val) = num (after a j.val); rw [spec i, spec j, H]),
        ?_⟩;
    simp [L]
  exact ⟨Equiv.ofBijective h bij, spec⟩

private lemma moddigit {e : ℕ} (a : U e) :
    digit a = ((-(num a : ZMod 3)) / (q e : ZMod 3)).val := by
  have Q : (q e : ZMod 3) ≠ 0 := by push_cast [q]; exact pow_ne_zero _ (by decide)
  have h := congrArg (fun n : ℕ ↦ (n : ZMod 3)) (rel a).1;
  push_cast only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add] at h;
  rw [show (3 : ZMod 3) = 0 by decide, zero_mul] at h
  have eq : ((digit a : ℕ) : ZMod 3) = -(num a : ZMod 3) / (q e : ZMod 3) :=
    (eq_div_iff Q).mpr (by linear_combination -h)
  rw [← eq, ZMod.val_cast_of_lt (rel a).2]

private lemma freq (t : ℕ) (a : U (t + 1)) (d : ℕ) :
    Nat.card { j : Fin (L (t + 1)) // (x a).padicDigit j.val = d } =
      Nat.card
        { i : Fin 5 × Fin (11 ^ t) //
          ((-(lifts t a i : ZMod 3)) / (q (t + 1) : ZMod 3)).val = d } :=
  by
  obtain ⟨e, E⟩ := liftEquiv t a; apply Nat.card_congr; apply e.subtypeEquiv; intro j;
  rw [digitAt, moddigit, E]

private def five (e : ℕ) : U e :=
  ZMod.unitOfCoprime 5 ((by decide : Nat.Coprime 5 11).pow_right _)

private lemma explicit (e : Fin 4) (d : Fin 3) :
    Nat.card { j : Fin (L e.val) // (x (five e.val)).padicDigit j.val = d.val } =
      (![![2, 2, 1], ![3, 2, 0], ![20, 18, 17], ![203, 202, 200]] : Fin 4 → Fin 3 → ℕ) e d := by
  have E :
    Nat.card { j : Fin (L e.val) // (x (five e.val)).padicDigit j.val = d.val } =
      Nat.card { j : Fin (L e.val) // digit (after (five e.val) j.val) = d.val } :=
    Nat.card_congr (Equiv.subtypeEquivRight fun j ↦ by rw [digitAt]);
  rw [E, Nat.card_eq_fintype_card, Fintype.card_subtype];
  exact
    (by decide +kernel :
        ∀ (e : Fin 4) (d : Fin 3),
          (Finset.univ.filter fun j : Fin (L e.val) ↦
                digit (after (five e.val) j.val) = d.val).card =
            (![![2, 2, 1], ![3, 2, 0], ![20, 18, 17], ![203, 202, 200]] : Fin 4 → Fin 3 → ℕ) e
              d)
      e d

private lemma rotate {e : ℕ} (a b : U e) :
    ((a : U e ⧸ Subgroup.zpowers (g e)) = b) ↔
      ∃ j : ℕ, ∀ n, (x a).padicDigit (n + j) = (x b).padicDigit n := by
  simp only [shift, QuotientGroup.eq, ← Subgroup.zpowers_inv (g := g e),
    ← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff, after, eq_inv_mul_iff_mul_eq]

private lemma coeX {e : ℕ} (a : U e) :
    ((x a : R) : ℚ_[3]) = -(num a : ℚ_[3]) / (q e : ℚ_[3]) := by
  apply (eq_div_iff (by exact_mod_cast (pow_ne_zero (e + 1) (by decide : 11 ≠ 0)))).mpr;
  have T := congrArg ((↑) : R → ℚ_[3]) (xr a);
  simpa only [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_neg] using T

private lemma unq {e : ℕ} (a : U e) (v : R)
    (H : (v : ℚ_[3]) = -(num a : ℚ_[3]) / (q e : ℚ_[3])) : v = x a :=
  Subtype.ext (H.trans (coeX a).symm)

end ElevenTernary
open ElevenTernary

/-- **The ternary digit cycles at powers of eleven.**

Let $m\ge1$ and $q=11^m$. For every reduced numerator $0<a<q$, the ternary digits of
$-a/q$ repeat from the start, and their positive periods are exactly the multiples of
$5\cdot11^{\max(m-2,0)}$. Two numerators have expansions differing only by rotation exactly
when their quotient modulo $q$ is a power of three. There are two rotation classes for
$m=1$ and twenty-two at every higher level.

Source: Keith Conrad, [The p-adic Expansion of Rational Numbers](https://kconrad.math.uconn.edu/blurbs/gradnumthy/rationalsinQp.pdf#page=2),
Example 2.3, gives the five-digit block for $-5/11$. The tower and rotation count follow
here by tracking the numerator under division by three. -/
public theorem ternary_digit_periods_and_cycles_at_powers_of_eleven (e : ℕ) :
    let q := 11 ^ (e + 1);
    let G := (ZMod q)ˣ;
    let g : G := ZMod.unitOfCoprime 3 ((by decide : Nat.Coprime 3 11).pow_right _);
    let H := Subgroup.zpowers g
    (∀ a : G, ∃ v : ℤ_[3], (v : ℚ_[3]) = -(a.val.val : ℚ_[3]) / (q : ℚ_[3])) ∧
      (∀ (a : G) (v : ℤ_[3]),
          (v : ℚ_[3]) = -(a.val.val : ℚ_[3]) / (q : ℚ_[3]) →
            ∀ j : ℕ, Function.Periodic v.padicDigit j ↔ 5 * 11 ^ (e - 1) ∣ j) ∧
        Nat.card (G ⧸ H) = (if e = 0 then 2 else 22) ∧
          ∀ (a b : G) (v w : ℤ_[3]),
            (v : ℚ_[3]) = -(a.val.val : ℚ_[3]) / (q : ℚ_[3]) →
              (w : ℚ_[3]) = -(b.val.val : ℚ_[3]) / (q : ℚ_[3]) →
                ((a : G ⧸ H) = b ↔ ∃ j : ℕ, ∀ n, v.padicDigit (n + j) = w.padicDigit n) := by
  refine ⟨fun a ↦ ⟨x a, coeX a⟩, fun a v h ↦ ?_, cycles e, fun a b v w h h' ↦ ?_⟩
  · rw [unq a v h]; exact period a
  · rw [unq a v h, unq b w h']; exact rotate a b

/-- **Digit frequencies from five numerator classes modulo 121.**

Let $q=121\cdot11^t$ with $t\ge0$ and let $a$ be a unit modulo $q$. For the ternary
expansion of the negative of its least numerator divided by $q$, take one full least period.
Start with the five least residues of $a3^{-i}$ modulo 121 for $0\le i<5$. To each $s$ add
$121j$ for $0\le j<11^t$. The frequency of digit $d$ equals the number of resulting $A$
with $-A/q\equiv d\pmod3$. For numerator five at denominators $11,121,1331,14641$ the
counts of $0,1,2$ are $(2,2,1)$, $(3,2,0)$, $(20,18,17)$ and $(203,202,200)$.

Source: Keith Conrad, [The p-adic Expansion of Rational Numbers](https://kconrad.math.uconn.edu/blurbs/gradnumthy/rationalsinQp.pdf#page=2),
Example 2.3. The frequency formula for all numerator cycles is derived from reduction at 121. -/
public theorem ternary_digit_frequencies_at_powers_of_eleven :
    (∀ (t : ℕ) (a : (ZMod (11 ^ (t + 2)))ˣ) (v : ℤ_[3]),
        (v : ℚ_[3]) = -(a.val.val : ℚ_[3]) / (11 ^ (t + 2) : ℚ_[3]) →
          let r : ZMod (11 ^ (t + 2)) →+* ZMod 121 :=
            ZMod.castHom (pow_dvd_pow 11 (by omega : 2 ≤ t + 2)) _;
          let s (i : Fin 5) := (r a.val * ((3 : ZMod 121)⁻¹) ^ i.val).val;
          ∀ d : ℕ,
            Nat.card { j : Fin (5 * 11 ^ t) // v.padicDigit j.val = d } =
              Nat.card
                { i : Fin 5 × Fin (11 ^ t) //
                  ((-((s i.1 + 121 * i.2.val : ℕ) : ZMod 3)) / (11 ^ (t + 2) : ZMod 3)).val =
                    d }) ∧
      ∀ (e : Fin 4) (v : ℤ_[3]),
        (v : ℚ_[3]) = -5 / (11 ^ (e.val + 1) : ℚ_[3]) →
          ∀ d : Fin 3,
            Nat.card { j : Fin (5 * 11 ^ (e.val - 1)) // v.padicDigit j.val = d.val } =
              (![![2, 2, 1], ![3, 2, 0], ![20, 18, 17], ![203, 202, 200]] : Fin 4 → Fin 3 → ℕ)
                e d := by
  constructor
  · intro t a v h;
    have H : (v : ℚ_[3]) = -(num a : ℚ_[3]) / (q (t + 1) : ℚ_[3]) := by simpa [q] using h
    rw [unq a v H]; dsimp only; intro d; have F := freq t a d;
    convert F using 3 <;>
      first
      | rfl
      | (simp [lifts, after, proj, pr, q, g, ← ZMod.inv_coe_unit, ZMod.coe_unitOfCoprime])
  · intro e v h;
    have S : num (five e.val) = 5 :=
      ZMod.val_cast_of_lt
        (by
          dsimp [q]; rw [pow_succ]; have P : 0 < 11 ^ e.val := by positivity
          omega)
    rw [unq (five e.val) v (by simpa [q, S] using h)]; exact explicit e

end MetaMathlibExt
