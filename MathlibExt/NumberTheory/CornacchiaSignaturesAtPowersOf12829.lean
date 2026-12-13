/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Primitive signatures and complete norm shells at powers of a split prime
-/

namespace PrimeCornacchia
private abbrev R :=
  Zsqrtd (-5)

private abbrev p : ℕ :=
  12829

private instance prime12829 : Fact p.Prime :=
  ⟨by norm_num [p]⟩

private def A : R :=
  ⟨52, 45⟩

private def B : R :=
  ⟨52, -45⟩

private noncomputable def ev : R →+* ZMod p :=
  Zsqrtd.lift ⟨3705, by decide⟩

private noncomputable def eb : R →+* ZMod p :=
  Zsqrtd.lift ⟨-3705, by decide⟩

private lemma nzA : ev A = 0 ∧ ev B ≠ 0 ∧ eb A ≠ 0 ∧ eb B = 0 := by decide

private instance domR : NoZeroDivisors R where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b}
    h := by
    have e := congrArg Zsqrtd.norm h
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_zero, mul_eq_zero] at e
    exact
      e.imp ((Zsqrtd.norm_eq_zero_iff (by decide : -5 < 0) a).mp)
        ((Zsqrtd.norm_eq_zero_iff (by decide : -5 < 0) b).mp)

private instance domainR : IsDomain R :=
  NoZeroDivisors.to_isDomain _

private def sgn (b : Bool) : R :=
  if b then -1 else 1

private lemma sgn0 (b : Bool) : sgn b ≠ 0 := by cases b <;> decide

private def term (i j : ℕ) (b : Bool) : R :=
  sgn b * A ^ i * B ^ j

private lemma normPow (z : R) (n : ℕ) : (z ^ n).norm = z.norm ^ n :=
  map_pow Zsqrtd.normMonoidHom z n

private lemma nTerm (i j : ℕ) (b : Bool) : (term i j b).norm = (p : ℤ) ^ (i + j) := by
  rw [term, Zsqrtd.norm_mul, Zsqrtd.norm_mul, normPow, normPow,
    show A.norm = (p : ℤ) by decide, show B.norm = (p : ℤ) by decide,
    show (sgn b).norm = 1 by cases b <;> decide, one_mul, pow_add]

private lemma lin (z : R) (he : ev z = 0) : A ∣ z := by
  change (z.re : ZMod p) + z.im * 3705 = 0 at he
  have hr : (p : ℤ) ∣ 52 * z.re + 225 * z.im := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    linear_combination (norm := ring_nf) 52 * he
    rw [show (192435 : ZMod p) = 0 by decide]; simp
  have hi : (p : ℤ) ∣ 52 * z.im - 45 * z.re := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    linear_combination (norm := ring_nf) -45 * he
    rw [show (166777 : ZMod p) = 0 by decide]; simp
  obtain ⟨x, hx⟩ := hr; obtain ⟨y, hy⟩ := hi; refine ⟨⟨x, y⟩, ?_⟩; ext
  · change z.re = 52 * x + -5 * 45 * y; dsimp [p] at hx hy; omega
  · change z.im = 52 * y + 45 * x; dsimp [p] at hx hy; omega

private lemma splitDiv (z : R) (n : ℕ) (h : z.norm = (p : ℤ) ^ (n + 1)) : A ∣ z ∨ B ∣ z := by
  have e : (ev z) * (eb z) = 0 := by
    calc
      _ = (z.norm : ZMod p) := by
        change
          (_ + _ * 3705) * (_ + _ * (-3705) : ZMod p) =
            ((z.re * z.re - -5 * z.im * z.im : ℤ) : ZMod p)
        push_cast; ring_nf; rw [show (13727025 : ZMod p) = -5 by decide]; ring
      _ = 0 := by rw [h, Int.cast_pow]; change (0 : ZMod p) ^ (n + 1) = 0; simp
  rcases mul_eq_zero.mp e with v | v
  · exact Or.inl (lin z v)
  · have hs : ev (star z) = 0 := by
      change (z.re : ZMod p) + (-z.im : ℤ) * 3705 = 0
      change (z.re : ZMod p) + z.im * (-3705) = 0 at v; push_cast; linear_combination v
    obtain ⟨t, ht⟩ := lin (star z) hs; refine Or.inr ⟨star t, ?_⟩
    simpa only [star_star, star_mul, show star A = B by decide, mul_comm (star t) B] using
      congrArg star ht

private lemma cover (n : ℕ) (z : R) (h : z.norm = (p : ℤ) ^ n) :
    ∃ i j b, i + j = n ∧ z = term i j b := by
  induction n generalizing z with
  |
    zero =>
    have e : z.re * z.re + 5 * z.im * z.im = 1 := by simpa [Zsqrtd.norm_def] using h
    have y : z.im = 0 := by
      by_contra ne; have pos := mul_self_pos.mpr ne; have : 1 ≤ z.im * z.im := by omega
      nlinarith [sq_nonneg z.re]
    rw [y] at e
    have x : z.re = 1 ∨ z.re = -1 := by
      rcases le_total 0 z.re with h | h <;> [left; right] <;>
        nlinarith [sq_nonneg (z.re - 1), sq_nonneg (z.re + 1)]
    rcases x with x | x
    · exact ⟨0, 0, false, rfl, by ext <;> simpa [term, sgn]⟩
    · exact ⟨0, 0, true, rfl, by ext <;> simpa [term, sgn]⟩
  | succ n ih =>
    rcases splitDiv z n h with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [Zsqrtd.norm_mul, show A.norm = (p : ℤ) by
      decide, pow_succ] at h
      obtain ⟨i, j, b, sz, rfl⟩ := ih w (by dsimp [p] at h ⊢; linarith)
      exact ⟨i + 1, j, b, by omega, by unfold term; rw [pow_succ]; ring⟩
    · rw [Zsqrtd.norm_mul, show B.norm = (p : ℤ) by
      decide, pow_succ] at h
      obtain ⟨i, j, b, sz, rfl⟩ := ih w (by dsimp [p] at h ⊢; linarith)
      exact ⟨i, j + 1, b, by omega, by unfold term; rw [pow_succ]; ring⟩

private lemma signsUnit (f : R →+* ZMod p) (b : Bool) : f (sgn b) ≠ 0 := by
  cases b <;> simp [sgn]

private lemma notMix (i j k l : ℕ) (a b : Bool) (_h : i + j = k + l) (lt : i < k) :
    term i j a ≠ term k l b := by
  intro bad; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt lt
  have ext : sgn a * B ^ j = sgn b * A ^ (d + 1) * B ^ l := by
    apply mul_left_cancel₀ (pow_ne_zero i (by decide : A ≠ 0)); unfold term at bad
    convert bad using 1 <;> ring
  have eq := congrArg ev ext
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, nzA.1, zero_pow (by omega),
    mul_zero, zero_mul] at eq
  exact mul_ne_zero (signsUnit ev a) (pow_ne_zero _ nzA.2.1) eq

private lemma uniq {i j k l : ℕ} {a b : Bool} (h : i + j = k + l)
    (eq : term i j a = term k l b) : i = k ∧ j = l ∧ a = b := by
  have z : i = k := by
    rcases lt_trichotomy i k with v | v | v
    · exact (notMix i j k l a b h v eq).elim
    · exact v
    · exact (notMix k l i j b a h.symm v eq.symm).elim
  subst k; have t : j = l := by omega
  subst l
  have s : sgn a = sgn b :=
    mul_right_cancel₀ (pow_ne_zero i (by decide : A ≠ 0))
      (mul_right_cancel₀ (pow_ne_zero j (by decide : B ≠ 0)) eq)
  exact ⟨rfl, rfl, by cases a <;> cases b <;> revert s <;> decide⟩

private abbrev Z (k : ℕ) :=
  ZMod (p ^ k)

private lemma atPrime (z : R) (n : ℕ) (h : z.norm = (p : ℤ) ^ (n + 1)) :
    IsCoprime z.re z.im ↔ (z.re : ZMod p) ≠ 0 ∨ (z.im : ZMod p) ≠ 0 := by
  rw [Int.isCoprime_iff_nat_coprime, Nat.coprime_iff_gcd_eq_one]; constructor
  · intro g; by_contra! bad; obtain ⟨a, b⟩ := bad
    have d : p ∣ z.re.natAbs.gcd z.im.natAbs :=
      Nat.dvd_gcd (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp a))
        (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp b))
    rw [g] at d; norm_num [p] at d
  · intro good; by_contra ne; obtain ⟨q, hq, div⟩ := Nat.exists_prime_and_dvd ne
    have dx := div.trans (Nat.gcd_dvd_left ..)
    have dy := div.trans (Nat.gcd_dvd_right ..)
    have x : (q : ℤ) ∣ z.re := Int.natCast_dvd.mpr dx
    have y : (q : ℤ) ∣ z.im := Int.natCast_dvd.mpr dy
    have d : (q : ℤ) ∣ (p : ℤ) ^ (n + 1) :=
      h ▸ dvd_sub (x.mul_right _) (y.mul_left _ |>.mul_right _)
    have nd : q ∣ p ^ (n + 1) := by exact_mod_cast d
    have qp : q = p :=
      (Nat.prime_dvd_prime_iff_eq hq (Fact.out : Nat.Prime p)).mp (hq.dvd_of_dvd_pow nd)
    subst q; rcases good with a | b
    · exact a ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr x)
    · exact b ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr y)

private lemma primitiveTerm (i j : ℕ) (b : Bool) (pos : 0 < i + j) :
    IsCoprime (term i j b).re (term i j b).im ↔ i = 0 ∨ j = 0 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'; let z := term i j b
  change IsCoprime z.re z.im ↔ _
  rw [atPrime z k ((nTerm i j b).trans (congrArg ((p : ℤ) ^ ·) hk))]
  have strip (f : R →+* ZMod p) (n : f z ≠ 0) (hf : f = ev ∨ f = eb) :
    (z.re : ZMod p) ≠ 0 ∨ (z.im : ZMod p) ≠ 0 := by
    by_contra! he; apply n
    rcases hf with rfl | rfl <;> change (z.re : ZMod p) + z.im * _ = 0 <;>
      simp [he.1, he.2]
  constructor
  · rintro g; by_contra! e; obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero e.1
    obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero e.2
    have eq : z = (p : R) * term u v b := by
      dsimp [z, term]; rw [pow_succ, pow_succ]
      rw [show (12829 : R) = A * B by decide]; ring
    rw [eq] at g
    simp [Zsqrtd.re_mul, Zsqrtd.im_mul, show (12829 : ZMod p) = 0 by decide] at g
  · rintro (rfl | rfl)
    · apply strip ev _ (Or.inl rfl); simp [z, term, nzA.2.1, signsUnit]
    · apply strip eb _ (Or.inr rfl); simp [z, term, nzA.2.2.1, signsUnit]

private noncomputable def πp (k : ℕ) : Z (k + 1) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) _

private lemma unitCriterion (k : ℕ) (u : Z (k + 1)) : IsUnit u ↔ πp k u ≠ 0 := by
  obtain ⟨n, rfl⟩ :=
    (show ∃ n : ℕ, (n : Z (k + 1)) = u from ⟨u.val, ZMod.natCast_zmod_val u⟩)
  rw [map_natCast,
    ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : Nat.Prime p) (by omega)]
  exact not_congr (ZMod.natCast_eq_zero_iff n p).symm

private abbrev X (n : ℕ) :=
  (A ^ n).re

private abbrev Y (n : ℕ) :=
  (A ^ n).im

private lemma coordinateNorm (n : ℕ) : X n ^ 2 + 5 * Y n ^ 2 = (p : ℤ) ^ n := by
  have h := normPow A n; rw [show A.norm = (p : ℤ) by
  decide] at h
  change (A ^ n).re * (A ^ n).re - -5 * (A ^ n).im * (A ^ n).im = _ at h
  linear_combination h

private lemma yInvert (k : ℕ) : IsUnit (Y (k + 1) : Z (k + 1)) := by
  rw [unitCriterion, map_intCast]; intro y
  have a : ev (A ^ (k + 1)) = 0 := by rw [map_pow, nzA.1, zero_pow (by omega)]
  have b : eb (A ^ (k + 1)) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ nzA.2.2.1
  change (X (k + 1) : ZMod p) + Y (k + 1) * 3705 = 0 at a
  change (X (k + 1) : ZMod p) + Y (k + 1) * (-3705) ≠ 0 at b
  simp only [y, zero_mul, add_zero] at a b; exact b a

private noncomputable def σ (n : ℕ) : Z n :=
  (X n : Z n) * (Y n : Z n)⁻¹

private lemma slope (k : ℕ) :
    σ (k + 1) * (Y (k + 1) : Z (k + 1)) = (X (k + 1) : Z (k + 1)) := by
  rw [σ, mul_assoc, ZMod.inv_mul_of_unit _ (yInvert k), mul_one]

private lemma root (k : ℕ) : σ (k + 1) ^ 2 = -5 := by
  have z := congrArg (Int.cast (R := Z (k + 1))) (coordinateNorm (k + 1)); push_cast at z
  have nil : ((p : Z (k + 1)) ^ (k + 1)) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  change ((12829 : Z (k + 1)) ^ (k + 1)) = 0 at nil; rw [nil] at z
  apply ((yInvert k).pow 2).mul_right_cancel; rw [← mul_pow, slope]; linear_combination z

private lemma reduction (k : ℕ) : πp k (σ (k + 1)) = (9124 : ZMod p) := by
  apply ((yInvert k).map (πp k)).mul_right_cancel
  rw [← map_mul, slope, map_intCast, map_intCast]
  have a : ev (A ^ (k + 1)) = 0 := by rw [map_pow, nzA.1, zero_pow (by omega)]
  change (X (k + 1) : ZMod p) + Y (k + 1) * 3705 = 0 at a
  rw [show (9124 : ZMod p) = -3705 by decide]; linear_combination a

private lemma rootAll (k : ℕ) (t : Z (k + 1)) :
    t ^ 2 = -5 ↔ t = σ (k + 1) ∨ t = -σ (k + 1) := by
  have h := root k; constructor
  · intro e
    have pr : (t - σ (k + 1)) * (t + σ (k + 1)) = 0 := by linear_combination e - h
    by_cases u : IsUnit (t + σ (k + 1))
    · exact Or.inl (sub_eq_zero.mp (u.mul_right_cancel (pr.trans (zero_mul _).symm)))
    · rw [unitCriterion, not_not] at u
      have v : IsUnit (t - σ (k + 1)) := by
        rw [unitCriterion, map_sub, reduction]; rw [map_add, reduction] at u; intro bad
        have g : (2 : ZMod p) * 9124 = 0 := by linear_combination u - bad
        exact (by decide : (2 : ZMod p) * 9124 ≠ 0) g
      exact
        Or.inr
          (eq_neg_of_add_eq_zero_left (v.mul_left_cancel (pr.trans (mul_zero _).symm)))
  · rintro (rfl | rfl) <;> simp [h]

private lemma liftCompat (k : ℕ) :
    let f : Z (k + 2) →+* Z (k + 1) := ZMod.castHom (pow_dvd_pow p (by omega)) _
    f (σ (k + 2)) = σ (k + 1) := by
  intro f
  have r : (f (σ (k + 2))) ^ 2 = -5 := by rw [← map_pow, root, map_neg, map_ofNat]
  rcases (rootAll k _).mp r with h | h
  · exact h
  · have e := congrArg (πp k) h; rw [map_neg, reduction] at e
    have same : ((πp k).comp f) = πp (k + 1) := by
      ext u
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective u; rw [map_intCast, map_intCast]
    rw [← RingHom.comp_apply, same, reduction] at e
    exact False.elim ((by decide : (9124 : ZMod p) ≠ -9124) e)

private lemma shell (k : ℕ) : Nat.card { z : R // z.norm = (p : ℤ) ^ k } = 2 * (k + 1) := by
  let f : Fin (k + 1) × Bool → { z : R // z.norm = (p : ℤ) ^ k } := fun ⟨i, b⟩ =>
    ⟨term i (k - i) b,
      (nTerm ..).trans (congrArg ((p : ℤ) ^ ·) (by have := i.isLt; omega))⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨i, b⟩ ⟨j, c⟩ h
      have g :=
        uniq (i := i.val) (k := j.val) (j := k - i.val) (l := k - j.val) (a := b) (b := c)
          (by have := i.isLt; have := j.isLt; omega) (congrArg Subtype.val h)
      exact Prod.ext (Fin.ext g.1) g.2.2
    · rintro ⟨z, h⟩; obtain ⟨i, j, b, e, rfl⟩ := cover k z h
      refine ⟨(⟨i, by omega⟩, b), Subtype.ext ?_⟩; change term i (k - i) b = _
      rw [show k - i = j by omega]
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_prod, Nat.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_bool, mul_comm]

private lemma allSlopes (k : ℕ) (t : Z (k + 1)) :
    (∃ z : R,
        z.norm = (p : ℤ) ^ (k + 1) ∧
          IsCoprime z.re z.im ∧ t * (z.im : Z (k + 1)) = z.re) ↔
      t = σ (k + 1) ∨ t = -σ (k + 1) := by
  constructor
  · rintro ⟨z, n, pr, eq⟩
    have yu : IsUnit (z.im : Z (k + 1)) := by
      rw [unitCriterion, map_intCast]; intro y
      have h := congrArg (πp k) eq
      rw [map_mul, map_intCast, map_intCast, y, mul_zero] at h
      rcases (atPrime z k n).mp pr with u | v
      · exact u h.symm
      · exact v y
    apply (rootAll k t).mp; apply (yu.pow 2).mul_right_cancel; rw [← mul_pow, eq]
    have nn := congrArg (Int.cast (R := Z (k + 1))) n
    change ((z.re * z.re - -5 * z.im * z.im : ℤ) : Z (k + 1)) = _ at nn; push_cast at nn
    rw [show (12829 : Z (k + 1)) ^ (k + 1) = 0 from by
        change ((p : Z (k + 1)) ^ (k + 1)) = 0
        rw [← Nat.cast_pow, ZMod.natCast_self]] at nn
    linear_combination nn
  · have n : (A ^ (k + 1)).norm = (p : ℤ) ^ (k + 1) := by
      rw [normPow, show A.norm = (p : ℤ) by decide]
    have prs : IsCoprime (X (k + 1)) (Y (k + 1)) := by
      have h := (primitiveTerm (k + 1) 0 false (by omega)).mpr (Or.inr rfl)
      simpa [term, sgn] using h
    rintro (rfl | rfl)
    · exact ⟨_, n, prs, slope k⟩
    · refine
        ⟨star (A ^ (k + 1)), by
          simp only [Zsqrtd.norm_def, Zsqrtd.re_star, Zsqrtd.im_star] at n ⊢
          linear_combination n, ?_, ?_⟩
      · simpa only [Zsqrtd.re_star, Zsqrtd.im_star] using prs.neg_right
      · simpa only [Zsqrtd.im_star, Zsqrtd.re_star, Int.cast_neg, neg_mul_neg] using
          slope k

/-- **Norm shells and primitive signatures at powers of 12829.**
Put $p=12829$ and $a=52+45\sqrt{-5}$. For each $k$ the integer solutions
of $x^2+5y^2=p^k$ are exactly the signed products of $j$ copies of $a$
and $k-j$ copies of its conjugate, without repetition. This gives
$2(k+1)$ solutions. For positive $k$ the primitive pairs come from the
two pure powers and their negatives.

Write $a^k=X+Y\sqrt{-5}$. Then $Y$ is invertible modulo $p^k$. The
primitive signatures $x/y$ are exactly $X/Y$ and its negative, which
are also all the square roots of $-5$ there. The positive-power choice
reduces compatibly, starting at 9124 modulo $p$ and 16212151 modulo
$p^2$.

Source: Joe Buhler and Stan Wagon, [Basic algorithms in number theory](https://library.slmath.org/books/Book44/files/02buhler.pdf#page=41),
§5.4, Example 3 and Theorem 30, pp. 64–65. The chapter gives the
prime-norm solution; the shells and signatures for all powers are
derived here. -/
public theorem cornacchia_signatures_at_powers_of_12829 :
    let p : ℕ := 12829
    let a : Zsqrtd (-5) := ⟨52, 45⟩
    let b : Zsqrtd (-5) := ⟨52, -45⟩
    let T (i j : ℕ) (s : Bool) := (if s then -1 else 1) * a ^ i * b ^ j
    (∀ n : ℕ,
        (∀ z : Zsqrtd (-5), z.norm = (p : ℤ) ^ n ↔ ∃ i j s, i + j = n ∧ z = T i j s) ∧
          Nat.card { z : Zsqrtd (-5) // z.norm = (p : ℤ) ^ n } = 2 * (n + 1)) ∧
      (∀ i j k l a b, i + j = k + l → T i j a = T k l b → i = k ∧ j = l ∧ a = b) ∧
        (∀ i j s, 0 < i + j → (IsCoprime (T i j s).re (T i j s).im ↔ i = 0 ∨ j = 0)) ∧
          let sig (n : ℕ) : ZMod (p ^ n) :=
            ((a ^ n).re : ZMod (p ^ n)) * ((a ^ n).im : ZMod (p ^ n))⁻¹
          (∀ k,
              IsUnit ((a ^ (k + 1)).im : ZMod (p ^ (k + 1))) ∧
                (∀ t : ZMod (p ^ (k + 1)),
                    (t ^ 2 = -5 ↔ t = sig (k + 1) ∨ t = -sig (k + 1)) ∧
                      ((∃ z : Zsqrtd (-5),
                          z.norm = (p : ℤ) ^ (k + 1) ∧
                            IsCoprime z.re z.im ∧
                              t * (z.im : ZMod (p ^ (k + 1))) = z.re) ↔
                        t = sig (k + 1) ∨ t = -sig (k + 1))) ∧
                  ZMod.castHom (pow_dvd_pow p (by omega : k + 1 ≤ k + 2))
                      (ZMod (p ^ (k + 1))) (sig (k + 2)) =
                    sig (k + 1)) ∧
            sig 1 = 9124 ∧ sig 2 = 16212151 := by
  intro _ _ _ _
  refine ⟨fun n => ⟨?_, shell n⟩, fun _ _ _ _ _ _ h e => uniq h e, primitiveTerm, ?_⟩
  · intro z; constructor
    · exact cover n z
    · rintro ⟨i, j, b, rfl, rfl⟩; exact nTerm i j b
  · intro _
    exact
      ⟨fun k => ⟨yInvert k, fun t => ⟨rootAll k t, allSlopes k t⟩, liftCompat k⟩, by
        decide +kernel, by decide +kernel⟩


end PrimeCornacchia
