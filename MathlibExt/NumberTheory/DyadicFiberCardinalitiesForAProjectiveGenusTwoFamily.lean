/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Congruence fibers of a genus-two family at two
-/
namespace DyadicProjectiveFibers
open Finset
private abbrev J :=
  Fin 4

private def H {R : Type*} [CommRing R] (k : J) (t x y : R) : R :=
  y ^ 2 +
    (![8 * t ^ 6 + t ^ 5 * x + x ^ 6 + x ^ 5 + 7,
          t ^ 5 * x ^ 5 + x ^ 6 * (8 * t ^ 6 + 7) + x + 1,
          7 * t ^ 6 + t * x ^ 5 + x ^ 6 + x + 8,
          t * x + x ^ 6 * (7 * t ^ 6 + 8) + x ^ 5 + 1] :
        J → R)
      k

private def dx {R : Type*} [CommRing R] (k : J) (t x : R) : R :=
  (![t ^ 5 + 6 * x ^ 5 + 5 * x ^ 4, 5 * t ^ 5 * x ^ 4 + 6 * x ^ 5 * (8 * t ^ 6 + 7) + 1,
        5 * t * x ^ 4 + 6 * x ^ 5 + 1, t + 6 * x ^ 5 * (7 * t ^ 6 + 8) + 5 * x ^ 4] :
      J → R)
    k

private lemma inc (k : J) (t x y r a b : ℤ) :
    ∃ z : ℤ,
      H k t (x + r * a) (y + r * b) =
        H k t x y + r * (dx k t x * a + 2 * y * b) + r ^ 2 * z := by
  fin_cases k
  · refine
      ⟨a ^ 6 * r ^ 4 + 6 * a ^ 5 * r ^ 3 * x + a ^ 5 * r ^ 3 +
                      15 * a ^ 4 * r ^ 2 * x ^ 2 +
                    5 * a ^ 4 * r ^ 2 * x +
                  20 * a ^ 3 * r * x ^ 3 +
                10 * a ^ 3 * r * x ^ 2 +
              15 * a ^ 2 * x ^ 4 +
            10 * a ^ 2 * x ^ 3 +
          b ^ 2,
        ?_⟩
    simp [H, dx]; ring
  · refine
      ⟨8 * a ^ 6 * r ^ 4 * t ^ 6 + 7 * a ^ 6 * r ^ 4 + 48 * a ^ 5 * r ^ 3 * t ^ 6 * x +
                                a ^ 5 * r ^ 3 * t ^ 5 +
                              42 * a ^ 5 * r ^ 3 * x +
                            120 * a ^ 4 * r ^ 2 * t ^ 6 * x ^ 2 +
                          5 * a ^ 4 * r ^ 2 * t ^ 5 * x +
                        105 * a ^ 4 * r ^ 2 * x ^ 2 +
                      160 * a ^ 3 * r * t ^ 6 * x ^ 3 +
                    10 * a ^ 3 * r * t ^ 5 * x ^ 2 +
                  140 * a ^ 3 * r * x ^ 3 +
                120 * a ^ 2 * t ^ 6 * x ^ 4 +
              10 * a ^ 2 * t ^ 5 * x ^ 3 +
            105 * a ^ 2 * x ^ 4 +
          b ^ 2,
        ?_⟩
    simp [H, dx]; ring
  · refine
      ⟨a ^ 6 * r ^ 4 + a ^ 5 * r ^ 3 * t + 6 * a ^ 5 * r ^ 3 * x +
                      5 * a ^ 4 * r ^ 2 * t * x +
                    15 * a ^ 4 * r ^ 2 * x ^ 2 +
                  10 * a ^ 3 * r * t * x ^ 2 +
                20 * a ^ 3 * r * x ^ 3 +
              10 * a ^ 2 * t * x ^ 3 +
            15 * a ^ 2 * x ^ 4 +
          b ^ 2,
        ?_⟩
    simp [H, dx]; ring
  · refine
      ⟨7 * a ^ 6 * r ^ 4 * t ^ 6 + 8 * a ^ 6 * r ^ 4 + 42 * a ^ 5 * r ^ 3 * t ^ 6 * x +
                                48 * a ^ 5 * r ^ 3 * x +
                              a ^ 5 * r ^ 3 +
                            105 * a ^ 4 * r ^ 2 * t ^ 6 * x ^ 2 +
                          120 * a ^ 4 * r ^ 2 * x ^ 2 +
                        5 * a ^ 4 * r ^ 2 * x +
                      140 * a ^ 3 * r * t ^ 6 * x ^ 3 +
                    160 * a ^ 3 * r * x ^ 3 +
                  10 * a ^ 3 * r * x ^ 2 +
                105 * a ^ 2 * t ^ 6 * x ^ 4 +
              120 * a ^ 2 * x ^ 4 +
            10 * a ^ 2 * x ^ 3 +
          b ^ 2,
        ?_⟩
    simp [H, dx]; ring

private def allowed (k : J) (x : ℕ) : Prop :=
  k.val % 2 = 0 ∨ x % 2 = 0

private instance instAllowed (j : J) (x : ℕ) : Decidable (allowed j x) := by
  unfold allowed; infer_instance

private def good (k : J) (w x y : ℕ) : Prop :=
  allowed k x ∧ (dx k (w : ZMod 4) x ≠ 0 ∨ 2 * (y : ZMod 4) ≠ 0)

private instance instGood (k : J) (w x y : ℕ) : Decidable (good k w x y) := by
  unfold good allowed; infer_instance

private def aff (k : J) (w q : ℕ) : Finset (ℕ × ℕ) :=
  ((range q) ×ˢ (range q)).filter
    (fun z => good k w z.1 z.2 ∧ (q : ℤ) ∣ H k (w : ℤ) z.1 z.2)

private lemma mem (k : J) (w q x y : ℕ) :
    (x, y) ∈ aff k w q ↔ x < q ∧ y < q ∧ good k w x y ∧ (q : ℤ) ∣ H k (w : ℤ) x y := by
  simp [aff, and_assoc]

private lemma castH (k : J) (w x y : ℕ) (q : ℕ) :
    ((H k (w : ℤ) x y : ℤ) : ZMod q) = H k (w : ZMod q) x y := by fin_cases k <;> simp [H]

private lemma castDx (k : J) (w x : ℕ) :
    ((dx k (w : ℤ) x : ℤ) : ZMod 4) = dx k (w : ZMod 4) x := by fin_cases k <;> simp [dx]

private lemma eqH (k : J) (w x y q : ℕ) :
    ((q : ℤ) ∣ H k (w : ℤ) x y) ↔ H k (w : ZMod q) x y = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, castH]

private lemma goodShift (k : J) (w r x y a b : ℕ) (h : 4 ∣ r) :
    good k w (x + r * a) (y + r * b) ↔ good k w x y := by
  obtain ⟨v, rfl⟩ := h
  unfold good allowed; push_cast
  simp [Nat.add_mod, Nat.mul_mod, show (4 : ZMod 4) = 0 by decide]

private def cell (k : J) (w r m x y : ℕ) : Finset (ℕ × ℕ) :=
  if good k w x y then
    ((range m) ×ˢ (range m)).filter
      (fun u => ((r * m : ℕ) : ℤ) ∣ H k (w : ℤ) (x + r * u.1 : ℕ) (y + r * u.2 : ℕ))
  else ∅

private lemma memCell (k : J) (w r m x y a b : ℕ) :
    (a, b) ∈ cell k w r m x y ↔
      a < m ∧
        b < m ∧
          good k w x y ∧
            ((r * m : ℕ) : ℤ) ∣ H k (w : ℤ) (x + r * a : ℕ) (y + r * b : ℕ) :=
  by unfold cell; split <;> simp_all [and_assoc]

private lemma partition (k : J) (w r m : ℕ) (hr : 0 < r) (zr : 4 ∣ r) :
    (aff k w (r * m)).card = ∑ z ∈ range r ×ˢ range r, (cell k w r m z.1 z.2).card := by
  let low := fun z : ℕ × ℕ => (z.1 % r, z.2 % r)
  rw [card_eq_sum_card_fiberwise (s := aff k w (r * m)) (t := range r ×ˢ range r) (f :=
      low)
      (fun z _ =>
        mem_product.mpr
          ⟨mem_range.mpr (Nat.mod_lt _ hr), mem_range.mpr (Nat.mod_lt _ hr)⟩)]
  apply sum_congr rfl; rintro ⟨x, y⟩ h; obtain ⟨hx, hy⟩ := mem_product.mp h
  rw [mem_range] at hx hy; symm; apply card_bij (fun u _ => (x + r * u.1, y + r * u.2))
  · rintro ⟨a, b⟩ h; obtain ⟨aa, bb, gd, div⟩ := (memCell ..).mp h; apply mem_filter.mpr
    refine ⟨(mem ..).mpr ⟨?_, ?_, (goodShift k w r x y a b zr).2 gd, div⟩, ?_⟩
    · nlinarith [Nat.mul_le_mul_left r (show a + 1 ≤ m by omega)]
    · nlinarith [Nat.mul_le_mul_left r (show b + 1 ≤ m by omega)]
    · simp [low, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ eq
    exact
      Prod.ext (Nat.eq_of_mul_eq_mul_left hr (Nat.add_left_cancel (Prod.mk.inj eq).1))
        (Nat.eq_of_mul_eq_mul_left hr (Nat.add_left_cancel (Prod.mk.inj eq).2))
  · rintro ⟨a, b⟩ h; obtain ⟨hm, eq⟩ := mem_filter.mp h
    obtain ⟨ha, hb, gd, div⟩ := (mem ..).mp hm; change (a % r, b % r) = (x, y) at eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    refine
      ⟨(a / r, b / r),
        (memCell ..).mpr
          ⟨(Nat.div_lt_iff_lt_mul hr).mpr (by simpa only [Nat.mul_comm] using ha),
            (Nat.div_lt_iff_lt_mul hr).mpr (by simpa only [Nat.mul_comm] using hb), ?_,
            ?_⟩,
        Prod.ext (Nat.mod_add_div ..) (Nat.mod_add_div ..)⟩
    · apply (goodShift k w r (a % r) (b % r) (a / r) (b / r) zr).1
      simpa only [Nat.mod_add_div] using gd
    · simpa only [Nat.mod_add_div] using div

private def line (m : ℕ) (c a b : ZMod m) : Finset (ℕ × ℕ) :=
  ((range m) ×ˢ (range m)).filter (fun z => c + a * z.1 + b * z.2 = 0)

private def red : ZMod 4 →+* ZMod 2 :=
  ZMod.castHom (by decide : 2 ∣ 4) _

private lemma lines :
    ∀ c a b : ZMod 4,
      a ≠ 0 ∨ b ≠ 0 → (line 4 c a b).card = 2 * (line 2 (red c) (red a) (red b)).card :=
  by decide +kernel

private lemma reduction (k : J) (w r m x y : ℕ) {c : ℤ} (hr : 0 < r) (hm : m ∣ r)
    (eq : H k (w : ℤ) x y = r * c) (gd : good k w x y) :
    cell k w r m x y =
      line m (c : ZMod m) ((dx k (w : ℤ) x : ℤ) : ZMod m) (2 * (y : ZMod m)) := by
  unfold cell line; rw [ite_eq_left gd]; apply filter_congr; rintro ⟨a, b⟩ _
  push_cast; obtain ⟨v, hv⟩ := inc k w x y r a b
  rw [hv, eq,
    show
      (r : ℤ) * c + r * (dx k (w : ℤ) x * a + 2 * y * b) + r ^ 2 * v =
        r * (c + dx k (w : ℤ) x * a + 2 * y * b + r * v)
      by ring,
    Int.mul_dvd_mul_iff_left (by exact_mod_cast hr.ne'), ←
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  have rz : (r : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr hm; push_cast
  rw [rz, zero_mul, add_zero]

private lemma noneCell (k : J) (w r m x y : ℕ) (h : ¬(r : ℤ) ∣ H k (w : ℤ) x y) :
    cell k w r m x y = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr; rintro ⟨a, b⟩ hm
  obtain ⟨_, _, _, d⟩ := (memCell ..).mp hm; push_cast at d
  obtain ⟨v, hv⟩ := inc k w x y r a b; rw [hv] at d; apply h; obtain ⟨c, hc⟩ := d
  refine ⟨m * c - (dx k (w : ℤ) x * a + 2 * y * b) - r * v, ?_⟩; linear_combination hc

private lemma twice (k : J) (w r : ℕ) (hr : 0 < r) (zr : 4 ∣ r) :
    (aff k w (r * 4)).card = 2 * (aff k w (r * 2)).card := by
  rw [partition k w r 4 hr zr, partition k w r 2 hr zr, mul_sum]; apply sum_congr rfl
  rintro ⟨x, y⟩ _; by_cases gd : good k w x y
  · by_cases h : (r : ℤ) ∣ H k (w : ℤ) x y
    · obtain ⟨c, eq⟩ := h
      rw [reduction k w r 4 x y hr zr eq gd,
        reduction k w r 2 x y hr (dvd_trans (by decide : 2 ∣ 4) zr) eq gd]
      let a : ℤ := dx k (w : ℤ) x
      have u :=
        lines (c : ZMod 4) (a : ZMod 4) (2 * (y : ZMod 4))
          (by change ((dx k (w : ℤ) x : ℤ) : ZMod 4) ≠ 0 ∨ _; rw [castDx]; exact gd.2)
      simpa only [map_intCast, map_mul, map_ofNat, map_natCast] using u
    · rw [noneCell k w r 4 x y h, noneCell k w r 2 x y h]; simp
  · simp [cell, gd]

private def baseCount (k : J) (w : ℕ) : ℕ :=
  if k = 0 then (if w % 2 = 0 then 20 else if w % 4 = 1 then 4 else 12)
  else if k = 1 then 4 else if k = 2 then 8 else 0

private lemma modCast {m r : ℕ} (h : m ∣ r) (n : ℕ) :
    ((n % r : ℕ) : ZMod m) = (n : ZMod m) := by
  rw [← ZMod.natCast_mod (n % r) m, Nat.mod_mod_of_dvd _ h, ZMod.natCast_mod]

private lemma first (k : J) (w : ℕ) (hw : k.val < 2 ∨ w % 2 = 0) :
    (aff k w 8).card = baseCount k w := by
  have eq : aff k w 8 = aff k (w % 8) 8 := by
    ext ⟨x, y⟩
    simp only [mem, eqH, good, modCast (by decide : 4 ∣ 8), ZMod.natCast_mod]
  rw [eq]; let t : Fin 8 := Fin.ofNat 8 w
  have h : k.val < 2 ∨ t.val % 2 = 0 := by
    simpa only [t, Fin.val_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)] using hw
  have v :=
    (by decide +kernel :
        ∀ k : J,
          ∀ t : Fin 8,
            k.val < 2 ∨ t.val % 2 = 0 → (aff k t.val 8).card = baseCount k t.val)
      k t h
  simpa only [t, Fin.val_ofNat, baseCount, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8),
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)] using v

private lemma count (k : J) (w n : ℕ) (h : k.val < 2 ∨ w % 2 = 0) :
    (aff k w (8 * 2 ^ n)).card = 2 ^ n * baseCount k w := by
  induction n with
  | zero => simpa using first k w h
  | succ n ih =>
    have z := twice k w (4 * 2 ^ n) (by positivity) (dvd_mul_right ..)
    rw [show 4 * 2 ^ n * 2 = 8 * 2 ^ n by ring, ih,
      show 4 * 2 ^ n * 4 = 8 * 2 ^ (n + 1) by
    ring] at z
    rw [z]; ring

private def homogeneous {R : Type*} [CommRing R] (b : Bool) (t x z y : R) : R :=
  y ^ 2 +
    (if b then x ^ 6 + t * x ^ 5 * z + x * z ^ 5 + (8 + 7 * t ^ 6) * z ^ 6
    else x ^ 6 + x ^ 5 * z + t ^ 5 * x * z ^ 5 + (8 * t ^ 6 + 7) * z ^ 6)

private lemma scaling {R : Type*} [CommRing R] (b : Bool) (t x z y u : R) :
    homogeneous b t (u * x) (u * z) (u ^ 3 * y) = u ^ 6 * homogeneous b t x z y := by
  cases b <;> simp only [homogeneous, Bool.false_eq_true, ↓reduceIte] <;> ring

private def k (b inf : Bool) : J :=
  if b then (if inf then 3 else 2) else if inf then 1 else 0

private lemma special {R : Type*} [CommRing R] (b : Bool) (t x y : R) :
    H (k b false) t x y = homogeneous b t x 1 y ∧
      H (k b true) t x y = homogeneous b t 1 x y :=
  by cases b <;> simp [k, H, homogeneous] <;> constructor <;> ring

private def modulus (n : ℕ) : ℕ :=
  8 * 2 ^ n

private instance instN (n : ℕ) : NeZero (modulus n) :=
  ⟨by unfold modulus; positivity⟩

private abbrev R (n : ℕ) :=
  ZMod (modulus n)

private lemma unit (n u : ℕ) : IsUnit (u : R n) ↔ u % 2 = 1 := by
  rw [ZMod.isUnit_iff_coprime, show modulus n = 2 ^ (n + 3) by unfold modulus; ring,
    Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm,
    Nat.prime_two.coprime_iff_not_dvd]
  omega

private lemma valid (j : J) (w x y n : ℕ) (h : (modulus n : ℤ) ∣ H j (w : ℤ) x y)
    (ok : j.val < 2 ∨ w % 2 = 0) (all : allowed j x) : good j w x y := by
  have v : (8 : ℤ) ∣ H j (w : ℤ) x y :=
    dvd_trans (by exact_mod_cast (dvd_mul_right 8 (2 ^ n))) h
  let a : Fin 8 := Fin.ofNat 8 x; let b : Fin 8 := Fin.ofNat 8 y
  let t : Fin 8 := Fin.ofNat 8 w
  have check :
    ∀ j : J,
      ∀ t a b : Fin 8,
        j.val < 2 ∨ t.val % 2 = 0 →
          allowed j a.val →
            H j (t.val : ZMod 8) a.val b.val = 0 → good j t.val a.val b.val :=
    by decide +kernel
  have mod2 (v : ℕ) : (v % 8) % 2 = v % 2 := Nat.mod_mod_of_dvd _ (by decide)
  have u :=
    check j t a b (by simpa [t, Fin.val_ofNat, mod2] using ok)
      (by simpa [a, allowed, Fin.val_ofNat, mod2] using all)
      (by simpa only [a, b, t, Fin.val_ofNat, ZMod.natCast_mod] using (eqH ..).mp v)
  simpa only [a, b, t, good, allowed, Fin.val_ofNat, mod2,
    modCast (by decide : 4 ∣ 8)] using u

private abbrev Pair (n : ℕ) :=
  R n × R n

private abbrev Triple (n : ℕ) :=
  R n × R n × R n

private def validPoint (n : ℕ) (b : Bool) (t : R n) (z : Triple n) : Prop :=
  (IsUnit z.1 ∨ IsUnit z.2.1) ∧ homogeneous b t z.1 z.2.1 z.2.2 = 0

private noncomputable def canon (n : ℕ) (b : Bool) (t : R n) : Finset (Triple n) :=
  open Classical in
    univ.filter (fun z => validPoint n b t z ∧ (z.2.1 = 1 ∨ (z.1 = 1 ∧ ¬IsUnit z.2.1)))

private def scale (n : ℕ) (u : (R n)ˣ) (z : Triple n) : Triple n :=
  (u.val * z.1, u.val * z.2.1, u.val ^ 3 * z.2.2)

private lemma scalar (n : ℕ) (u : (R n)ˣ) (b : Bool) (t : R n) (z : Triple n)
    (h : validPoint n b t z) : validPoint n b t (scale n u z) := by
  refine ⟨h.1.imp (fun v => u.isUnit.mul v) (fun v => u.isUnit.mul v), ?_⟩
  change homogeneous b t (u.val * z.1) (u.val * z.2.1) (u.val ^ 3 * z.2.2) = 0
  rw [scaling, h.2, mul_zero]

private lemma inverseScale (n : ℕ) (u : (R n)ˣ) (z : Triple n) :
    scale n u (scale n u⁻¹ z) = z := by
  rcases z with ⟨x, v, y⟩
  simp [scale, ← mul_assoc, ← mul_pow]

private lemma rep (n : ℕ) (b : Bool) (t : R n) (z : Triple n) (h : validPoint n b t z) :
    ∃! w : Triple n, w ∈ canon n b t ∧ ∃ u : (R n)ˣ, scale n u z = w := by
  classical
  have unique (x y : Triple n) (hx : x ∈ canon n b t) (hy : y ∈ canon n b t) (g : (R n)ˣ)
    (hg : scale n g x = y) : x = y := by
    obtain ⟨_, ax⟩ := (mem_filter.mp hx).2; obtain ⟨_, ay⟩ := (mem_filter.mp hy).2
    have uc : IsUnit y.2.1 ↔ IsUnit x.2.1 := by
      rw [← hg]
      change IsUnit (g.val * x.2.1) ↔ _; simp [g.isUnit]
    have eg : g = 1 := by
      apply Units.ext; rcases ax with a | ⟨a, na⟩ <;> rcases ay with b | ⟨b, nb⟩
      · have e := congrArg (fun w : Triple n => w.2.1) hg
        change g.val * x.2.1 = y.2.1 at e; simpa [a, b] using e
      · exact (nb (uc.2 (a ▸ isUnit_one))).elim
      · exact (na (uc.1 (b ▸ isUnit_one))).elim
      · have e := congrArg (fun w : Triple n => w.1) hg; change g.val * x.1 = y.1 at e
        simpa [a, b] using e
    subst g; simpa [scale] using hg
  have ex : ∃ w : Triple n, w ∈ canon n b t ∧ ∃ u : (R n)ˣ, scale n u z = w := by
    by_cases hh : IsUnit z.2.1
    · obtain ⟨g, eg⟩ := hh
      refine
        ⟨scale n g⁻¹ z, mem_filter.mpr ⟨mem_univ _, scalar _ _ _ _ _ h, Or.inl ?_⟩, g⁻¹,
          rfl⟩
      change (↑(g⁻¹) : (R n)) * z.2.1 = 1; rw [← eg, Units.inv_mul]
    · obtain ⟨g, eg⟩ := h.1.resolve_right hh
      refine
        ⟨scale n g⁻¹ z, mem_filter.mpr ⟨mem_univ _, scalar _ _ _ _ _ h, Or.inr ⟨?_, ?_⟩⟩,
          g⁻¹, rfl⟩
      · change (↑(g⁻¹) : (R n)) * z.1 = 1; rw [← eg, Units.inv_mul]
      · change ¬IsUnit ((↑(g⁻¹) : (R n)) * z.2.1); simp [hh]
  obtain ⟨w, hw, u, hu⟩ := ex; refine ⟨w, ⟨hw, u, hu⟩, ?_⟩; rintro v ⟨hv, g, hg⟩
  apply unique v w hv hw (u * g⁻¹); rw [← hg, ← hu]; rcases z with ⟨xx, zz, yy⟩
  simp [scale, ← mul_assoc, ← mul_pow]

private noncomputable def chart (n : ℕ) (b inf : Bool) (t : R n) : Finset (Triple n) :=
  open Classical in (canon n b t).filter (fun z => decide (z.2.1 ≠ 1) = inf)

private lemma chartSize (n : ℕ) (b inf : Bool) (w : ℕ) (ok : b = false ∨ w % 2 = 0) :
    (chart n b inf w).card = (aff (k b inf) w (modulus n)).card := by
  classical
  let j := k b inf
  have allow : j.val < 2 ∨ w % 2 = 0 := by
    rcases ok with rfl | t
    · left; cases inf <;> decide
    · exact Or.inr t
  symm
  apply
    card_bij
      (fun xy _ =>
        if inf then ((1 : R n), (xy.1 : R n), (xy.2 : R n))
        else ((xy.1 : R n), (1 : R n), (xy.2 : R n)))
  · rintro ⟨x, y⟩ h; obtain ⟨hx, hy, gd, d⟩ := (mem ..).mp h; have sol := (eqH ..).mp d
    have e := special b (w : R n) (x : R n) (y : R n); cases inf
    · apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨mem_univ _, ⟨Or.inr isUnit_one, ?_⟩, Or.inl rfl⟩, by simp⟩
      exact e.1 ▸ sol
    · have ev : x % 2 = 0 := by
        rcases gd.1 with t | h
        · cases b <;> contradiction
        · exact h
      have nu : ¬IsUnit (x : R n) := by rw [unit]; omega
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨mem_univ _, ⟨Or.inl isUnit_one, ?_⟩, Or.inr ⟨rfl, nu⟩⟩, ?_⟩
      · exact e.2 ▸ sol
      · change decide ((x : R n) ≠ 1) = true
        exact decide_eq_true (fun v => nu (v ▸ isUnit_one))
  · rintro ⟨x, y⟩ h ⟨v, u⟩ g eq; obtain ⟨hx, hy, _, _⟩ := (mem ..).mp h
    obtain ⟨hv, hu, _, _⟩ := (mem ..).mp g
    have unique {a b : ℕ} (aa : a < modulus n) (bb : b < modulus n)
      (h : (a : R n) = (b : R n)) : a = b := by
      simpa only [ZMod.val_natCast_of_lt aa, ZMod.val_natCast_of_lt bb] using
        congrArg ZMod.val h
    cases inf
    · change ((x : R n), (1 : R n), (y : R n)) = ((v : R n), 1, (u : R n)) at eq
      exact
        Prod.ext (unique hx hv (Prod.mk.inj eq).1)
          (unique hy hu (Prod.mk.inj (Prod.mk.inj eq).2).2)
    · change ((1 : R n), (x : R n), (y : R n)) = (1, (v : R n), (u : R n)) at eq
      obtain ⟨e, f⟩ := Prod.mk.inj (Prod.mk.inj eq).2
      exact Prod.ext (unique hx hv e) (unique hy hu f)
  · rintro ⟨x, z, y⟩ h; obtain ⟨hc, hs⟩ := mem_filter.mp h
    obtain ⟨valp, cc⟩ := (mem_filter.mp hc).2; cases inf
    · have zz : z = 1 := by simpa using hs
      subst z
      have dh : (modulus n : ℤ) ∣ H (k b false) (w : ℤ) x.val y.val :=
        (eqH ..).2
          (by
            simpa only [ZMod.natCast_zmod_val] using
              (special b (w : R n) x y).1.trans valp.2)
      have aw : allowed (k b false) x.val := by cases b <;> exact Or.inl rfl
      exact
        ⟨(x.val, y.val),
          (mem ..).mpr ⟨x.val_lt, y.val_lt, valid _ _ _ _ _ dh allow aw, dh⟩, by simp⟩
    · have nz : z ≠ 1 := by simpa using hs
      obtain ⟨eqx, ne⟩ := cc.resolve_left nz; change x = 1 at eqx; subst x
      have even : z.val % 2 = 0 := by
        have u : ¬IsUnit (z.val : R n) := by simpa only [ZMod.natCast_zmod_val] using ne
        rw [unit] at u; omega
      have dz : (modulus n : ℤ) ∣ H (k b true) (w : ℤ) z.val y.val :=
        (eqH ..).2
          (by
            simpa only [ZMod.natCast_zmod_val] using
              (special b (w : R n) z y).2.trans valp.2)
      exact
        ⟨(z.val, y.val),
          (mem ..).mpr ⟨z.val_lt, y.val_lt, valid _ _ _ _ _ dz allow (Or.inr even), dz⟩,
          by simp⟩

private lemma sizes (n w : ℕ) (b : Bool) (h : b = false ∨ w % 2 = 0) :
    (canon n b w).card =
      if b then modulus n
      else
        if w % 2 = 0 then 3 * modulus n
        else if w % 4 = 1 then modulus n else 2 * modulus n := by
  classical
  have part : (chart n b true w).card + (chart n b false w).card = (canon n b w).card := by
    simpa only [chart, decide_eq_true_eq, decide_eq_false_iff_not, not_not] using
      (card_filter_add_card_filter_not (s := canon n b w) (fun z => z.2.1 ≠ 1))
  rw [← part, chartSize _ _ _ _ h, chartSize _ _ _ _ h]
  change (aff (k b true) w (8 * 2 ^ n)).card + (aff (k b false) w (8 * 2 ^ n)).card = _
  have c (inf : Bool) : (k b inf).val < 2 ∨ w % 2 = 0 := by
    rcases h with rfl | e
    · left; cases inf <;> decide
    · exact Or.inr e
  rw [count _ w n (c true), count _ w n (c false)]
  cases b <;>
      simp only [baseCount, k, Bool.false_eq_true, ↓reduceIte, Fin.isValue, Fin.reduceEq,
        modulus] <;>
    try split_ifs
  all_goals ring

private def baseSet (q : ℕ) : Finset (Bool × ℕ) :=
  ((univ : Finset Bool) ×ˢ range q).filter (fun z => z.1 = false ∨ z.2 % 2 = 0)

private def typ (x : Bool × ℕ) : ℕ :=
  if x.1 then 1 else if x.2 % 2 = 0 then 3 else if x.2 % 4 = 1 then 1 else 2

private def tag (i : Fin 6) (x : ℕ) : Bool × ℕ :=
  if i.val < 4 then (false, 4 * x + i.val) else (true, 4 * x + 2 * (i.val - 4))

private def index (z : Bool × ℕ) : Fin 6 :=
  if z.1 then Fin.ofNat 6 (4 + z.2 % 4 / 2) else Fin.ofNat 6 (z.2 % 4)

private lemma tagIdx (i : Fin 6) (x : ℕ) : index (tag i x) = i ∧ (tag i x).2 / 4 = x := by
  constructor
  · apply Fin.ext; fin_cases i <;> simp [tag, index]
  · fin_cases i <;> simp [tag] <;> omega

private lemma fibers (n : ℕ) (k : Fin 3) :
    ((baseSet (modulus n)).filter (fun z => typ z = k.val + 1)).card =
      (![3, 1, 2] : Fin 3 → ℕ) k * (2 * 2 ^ n) := by
  let t := 2 * 2 ^ n
  let S : Finset (Fin 6) := univ.filter (fun i => typ (tag i 0) = k.val + 1)
  have card : S.card = (![3, 1, 2] : Fin 3 → ℕ) k :=
    (by decide +kernel :
        ∀ k : Fin 3,
          (univ.filter (fun i : Fin 6 => typ (tag i 0) = k.val + 1)).card =
            (![3, 1, 2] : Fin 3 → ℕ) k)
      k
  rw [← card]; change _ = S.card * t; rw [← card_range t, ← card_product]; symm
  apply card_bij (fun z _ => tag z.1 z.2)
  · rintro ⟨i, x⟩ h; obtain ⟨hi, hx⟩ := mem_product.mp h
    have ti : typ (tag i 0) = k.val + 1 := (mem_filter.mp hi).2; rw [mem_range] at hx
    rw [mem_filter]; constructor
    · simp only [baseSet, mem_filter, mem_product, mem_univ, true_and, mem_range, tag]
      fin_cases i <;> simp [modulus] at * <;> omega
    · rw [← ti]; fin_cases i <;> simp [tag, typ, Nat.add_mod, Nat.mul_mod]
  · rintro ⟨i, x⟩ _ ⟨j, y⟩ _ h; apply Prod.ext
    · exact (tagIdx i x).1.symm.trans ((congrArg index h).trans (tagIdx j y).1)
    · exact
        (tagIdx i x).2.symm.trans
          ((congrArg (fun z : Bool × ℕ => z.2 / 4) h).trans (tagIdx j y).2)
  · rintro ⟨b, x⟩ h; obtain ⟨hm, hk⟩ := mem_filter.mp h
    have u : x < modulus n ∧ (b = false ∨ x % 2 = 0) := by simpa [baseSet] using hm
    let i := index (b, x)
    have eq : tag i (x / 4) = (b, x) := by
      cases b
      · change
          (if (x % 4) % 6 < 4 then (false, 4 * (x / 4) + (x % 4) % 6) else _) =
            (false, x)
        rw [Nat.mod_eq_of_lt (by omega : x % 4 < 6),
          ite_eq_left (Nat.mod_lt _ (by decide))]
        congr 1; omega
      · have ev : x % 2 = 0 := u.2.resolve_left (by decide)
        change
          (if (4 + x % 4 / 2) % 6 < 4 then _
            else (true, 4 * (x / 4) + 2 * ((4 + x % 4 / 2) % 6 - 4))) =
            (true, x)
        rw [Nat.mod_eq_of_lt (by omega : 4 + x % 4 / 2 < 6), ite_eq_right (by omega)]
        congr 1; omega
    refine
      ⟨(i, x / 4),
        mem_product.mpr
          ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩,
            mem_range.mpr (by unfold t; unfold modulus at u; omega)⟩,
        eq⟩
    rw [← eq] at hk
    have e (j : Fin 6) : typ (tag j (x / 4)) = typ (tag j 0) := by
      fin_cases j <;> simp [tag, typ, Nat.add_mod, Nat.mul_mod]
    exact (e i).symm.trans hk

private lemma canonMem (n : ℕ) (b : Bool) (w : ℕ) (z : Triple n) :
    z ∈ canon n b w ↔
      (IsUnit z.1 ∨ IsUnit z.2.1) ∧
        homogeneous b (w : R n) z.1 z.2.1 z.2.2 = 0 ∧
          (z.2.1 = 1 ∨ z.1 = 1 ∧ ¬IsUnit z.2.1) :=
  by classical simp [canon, validPoint, and_assoc]

/--
**Dyadic sizes of the projective fibers.** Let $n\ge3$, $q=2^n$ and $R=\mathbf Z/q\mathbf
Z$. On the base $\mathbf P^1(R)$ use the fiber sextic
$$F_t(x,z)=x^6+x^5z+t^5xz^5+(8t^6+7)z^6$$
at $(t:1)$, and
$$G_T(x,z)=x^6+Tx^5z+xz^5+(8+7T^6)z^6$$
at $(1:T)$ for $T\in2R$. For the relevant form $H$, count $Y^2=-H(x,z)$ with $x,z$
generating the unit ideal, identifying $(x,z,Y)$ with $(\lambda x,\lambda z,\lambda^3Y)$ for
each unit $\lambda$ of $R$.

The fiber at $(t:1)$ has $3q$ points for even $t$, $q$ points for $t\equiv1\pmod4$, and $2q$
points for $t\equiv3\pmod4$. Every fiber at $(1:T)$ with $T$ even has $q$ points. Thus the
fiber sizes $q,2q,3q$ occur at $3q/4,q/4,q/2$ base points, respectively. This counts the
integral congruence models, not just their smooth points.

Source: Jean-Louis Colliot-Thélène and Bjorn Poonen, [Algebraic families of nonzero elements of Shafarevich-Tate groups](https://swc-math.github.io/aws/1999/99PoonenSha.pdf#page=4), §2.2, p. 3, equations (2.1)–(2.2), and §2.3, p. 4, Lemma 2.2. The source proves local existence. The exact dyadic cardinalities on both coordinate charts are derived here.
-/
public theorem dyadic_fiber_cardinalities_for_a_projective_genus_two_family (n : ℕ) :
    let q := 8 * 2 ^ n
    let A := ZMod q
    let T := A × A × A
    let h (b : Bool) (t : A) (z : T) :=
      let x := z.1
      let v := z.2.1
      let y := z.2.2
      y ^ 2 +
        (if b then x ^ 6 + t * x ^ 5 * v + x * v ^ 5 + (8 + 7 * t ^ 6) * v ^ 6
        else x ^ 6 + x ^ 5 * v + t ^ 5 * x * v ^ 5 + (8 * t ^ 6 + 7) * v ^ 6)
    let base :=
      ((univ : Finset Bool) ×ˢ range q).filter (fun z => z.1 = false ∨ z.2 % 2 = 0)
    ∃ S : Bool → ℕ → Finset T,
      (∀ (b : Bool) (w : ℕ),
          ∀ z : T,
            z ∈ S b w ↔
              (IsUnit z.1 ∨ IsUnit z.2.1) ∧
                h b w z = 0 ∧ (z.2.1 = 1 ∨ (z.1 = 1 ∧ ¬IsUnit z.2.1))) ∧
        (∀ (b : Bool) (w : ℕ),
            ∀ z : T,
              (IsUnit z.1 ∨ IsUnit z.2.1) →
                h b w z = 0 →
                  ∃! v : T,
                    v ∈ S b w ∧
                      ∃ u : Aˣ, (u.val * z.1, u.val * z.2.1, u.val ^ 3 * z.2.2) = v) ∧
          (∀ b w,
              b = false ∨ w % 2 = 0 →
                (S b w).card =
                  (if b then q
                  else if w % 2 = 0 then 3 * q else if w % 4 = 1 then q else 2 * q)) ∧
            ∀ k : Fin 3,
              (base.filter (fun z => (S z.1 z.2).card = (k.val + 1) * q)).card =
                (![3, 1, 2] : Fin 3 → ℕ) k * (q / 4) := by
  intro q A T h base; refine ⟨fun b w => canon n b w, ?_, ?_, fun b w => sizes n w b, ?_⟩
  · intro b w z; exact canonMem n b w z
  · intro b w z v e; exact rep n b w z ⟨v, e⟩
  · intro k; have qp : 0 < modulus n := by unfold modulus; positivity
    have sz (z : Bool × ℕ) (hz : z ∈ baseSet (modulus n)) :
      (canon n z.1 (z.2 : R n)).card = typ z * modulus n := by
      rw [sizes n z.2 z.1 (mem_filter.mp hz).2]; unfold typ; split_ifs <;> simp
    change
      (((baseSet (modulus n)).filter
            (fun z => (canon n z.1 (z.2 : R n)).card = (k.val + 1) * modulus n)).card) =
        _
    have eq :
      ((baseSet (modulus n)).filter
          (fun z => (canon n z.1 (z.2 : R n)).card = (k.val + 1) * modulus n)) =
        (baseSet (modulus n)).filter (fun z => typ z = k.val + 1) :=
      by apply filter_congr; intro z hz; rw [sz z hz]; exact Nat.mul_left_inj qp.ne'
    rw [eq, fibers]; congr 1; unfold q; omega


end DyadicProjectiveFibers
