/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Data.ZMod.QuotientRing
import Mathlib

/-! # Signs and powers of two in the units modulo powers of three and five -/
namespace MetaMathlibExt
namespace SignedBinary
noncomputable section
private local instance fivePrime : Fact (Nat.Prime 5) :=
  ⟨by decide⟩

private abbrev A (a : ℕ) :=
  3 ^ (a + 1)

private abbrev B (b : ℕ) :=
  5 ^ (b + 1)

private abbrev m (a : ℕ) :=
  2 * 3 ^ a

private abbrev h (b : ℕ) :=
  4 * 5 ^ b

private abbrev len (a b : ℕ) :=
  4 * 3 ^ a * 5 ^ b

private abbrev n (a b : ℕ) :=
  A a * B b

private lemma cop (a b : ℕ) : (A a).Coprime (B b) :=
  (by decide : Nat.Coprime 3 5).pow ..

private lemma orderLift (p l j : ℕ) (P : p.Prime) (P2 : p ≠ 2) (D : orderOf (2 : ZMod p) = l)
    (l0 : l ≠ 0) (u : ℤ) (U : ¬(p : ℤ) ∣ u) (E : (2 : ℤ) ^ l = 1 + p * u) :
    orderOf (2 : ZMod (p ^ (j + 1))) = l * p ^ j := by
  let f := ZMod.castHom (dvd_pow_self p (by omega : j + 1 ≠ 0)) (ZMod p)
  have K : l ∣ orderOf (2 : ZMod (p ^ (j + 1))) := by
    have V := orderOf_map_dvd f.toMonoidHom (2 : ZMod (p ^ (j + 1)));
    simpa only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_ofNat, D] using V
  have H := ZMod.orderOf_one_add_mul_prime P P2 u U j;
  have W : (2 : ZMod (p ^ (j + 1))) ^ l = 1 + p * (u : ZMod (p ^ (j + 1))) := by
    have W := congrArg (fun z : ℤ ↦ (z : ZMod (p ^ (j + 1)))) E; push_cast at W; exact W
  rw [← W, orderOf_pow_of_dvd l0 K] at H; rw [← H, Nat.mul_div_cancel' K]

private lemma o3 (a : ℕ) : orderOf (2 : ZMod (A a)) = m a := by
  rw [orderLift 3 2 a Nat.prime_three (by decide) (orderOf_eq_prime (by decide) (by decide))
      (by decide) 1 (by decide) (by decide)]

private lemma o5 (b : ℕ) : orderOf (2 : ZMod (B b)) = h b := by
  have H : orderOf (2 : ZMod 5) = 4 :=
    orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  exact orderLift 5 4 b (by decide) (by decide) H (by decide) 3 (by decide) (by decide)

private lemma lcmEq (a b : ℕ) : (m a).lcm (h b) = len a b := by
  have C : (3 ^ a).Coprime (2 * 5 ^ b) :=
    ((by decide : Nat.Coprime 3 2).pow_left a).mul_right
      ((by decide : Nat.Coprime 3 5).pow a b)
  change (2 * 3 ^ a).lcm (4 * 5 ^ b) = _;
  rw [show 4 * 5 ^ b = 2 * (2 * 5 ^ b) by ring, Nat.lcm_mul_left, C.lcm_eq_mul]; dsimp [len];
  ring

private lemma go (a b : ℕ) : orderOf (2 : ZMod (n a b)) = len a b := by
  let e := ZMod.chineseRemainder (cop a b);
  rw [← orderOf_injective e.toMonoidHom e.injective,
    show e.toMonoidHom 2 = 2 from map_ofNat e 2, Prod.orderOf];
  exact (congrArg₂ Nat.lcm (o3 a) (o5 b)).trans (lcmEq a b)

private lemma phi (a b : ℕ) : (n a b).totient = 2 * len a b := by
  rw [Nat.totient_mul (cop a b), Nat.totient_prime_pow_succ Nat.prime_three,
    Nat.totient_prime_pow_succ (by decide : Nat.Prime 5)];
  dsimp [len]; ring

private def eval2 {G : Type*} [CommGroup G] (k : ℕ) [NeZero k] (g : G) (H : g ^ k = 1) :
    Multiplicative (ZMod k) →* G
    where
  toFun a := g ^ a.toAdd.val
  map_one' := by change g ^ (0 : ZMod k).val = 1; simp
  map_mul' a
    b := by
    change g ^ (a.toAdd + b.toAdd).val = g ^ a.toAdd.val * g ^ b.toAdd.val;
    rw [ZMod.val_add, ← pow_add];
    conv_rhs =>
      rw [← Nat.div_add_mod (a.toAdd.val + b.toAdd.val) k, pow_add, pow_mul, H, one_pow,
        one_mul]

private def two (a b : ℕ) : (ZMod (n a b))ˣ :=
  ZMod.unitOfCoprime 2
    (((by decide : Nat.Coprime 2 3).pow_right _).mul_right
      ((by decide : Nat.Coprime 2 5).pow_right _))

private lemma tv (a b : ℕ) : ((two a b).val : ZMod (n a b)) = 2 :=
  rfl

private lemma tu (a b : ℕ) : orderOf (two a b) = len a b := by rw [← orderOf_units, tv, go]

private abbrev I (a b : ℕ) :=
  Multiplicative (ZMod 2) × Multiplicative (ZMod (len a b))

private def code (a b : ℕ) : I a b →* (ZMod (n a b))ˣ :=
  let f := eval2 2 (-1 : (ZMod (n a b))ˣ) (by simp);
  let g := eval2 (len a b) (two a b) ((tu a b) ▸ pow_orderOf_eq_one _);
  f.coprod g

private lemma cv (a b : ℕ) (v : I a b) :
    (code a b v).val = (-1 : ZMod (n a b)) ^ v.1.toAdd.val * 2 ^ v.2.toAdd.val := by
  change
    ((((-1 : (ZMod (n a b))ˣ) ^ v.1.toAdd.val * (two a b) ^ v.2.toAdd.val) :
          (ZMod (n a b))ˣ) :
        ZMod (n a b)) =
      _;
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, tv]

private def proj (a b : ℕ) (p : ℕ) (D : p ∣ n a b) : ZMod (n a b) →+* ZMod p :=
  ZMod.castHom D _

private lemma d3 (a b : ℕ) : 3 ∣ n a b :=
  dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : a + 1 ≠ 0)) _

private lemma d5 (a b : ℕ) : 5 ∣ n a b :=
  dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega : b + 1 ≠ 0)) _

private def chi (a b : ℕ) (x : ZMod (n a b)) : ℤ :=
  quadraticChar (ZMod 3) (proj a b 3 (d3 ..) x) *
    quadraticChar (ZMod 5) (proj a b 5 (d5 ..) x)

private lemma charVal (a b : ℕ) (v : I a b) :
    chi a b (code a b v).val = (-1 : ℤ) ^ v.1.toAdd.val := by
  have E (p : ℕ) [Fact p.Prime] (H : p = 3 ∨ p = 5) (x : ZMod p) (X : x ≠ 0) :
    quadraticChar (ZMod p) x = if x ^ (p / 2) = 1 then 1 else -1 := by
    rw [quadraticChar_eq_pow_of_char_ne_two (by rw [ZMod.ringChar_zmod_n]; omega) X,
      ZMod.card]
  have h3a : quadraticChar (ZMod 3) (-1) = -1 :=
    (E 3 (Or.inl rfl) (-1) (by decide)).trans (by decide)
  have h3b : quadraticChar (ZMod 3) 2 = -1 :=
    (E 3 (Or.inl rfl) 2 (by decide)).trans (by decide)
  have h5a : quadraticChar (ZMod 5) (-1) = 1 :=
    (E 5 (Or.inr rfl) (-1) (by decide)).trans (by decide)
  have h5b : quadraticChar (ZMod 5) 2 = -1 :=
    (E 5 (Or.inr rfl) 2 (by decide)).trans (by decide)
  rw [chi, cv];
  simp only [map_mul, map_pow, map_neg, map_one, map_ofNat, h3a, h3b, h5a, h5b, one_pow,
    one_mul, mul_assoc, ← mul_pow];
  simp

private lemma bij (a b : ℕ) : Function.Bijective (code a b) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr; constructor
  · rintro ⟨s, v⟩ ⟨t, w⟩ H; have C := congrArg (fun x : (ZMod (n a b))ˣ ↦ chi a b x.val) H;
    rw [charVal, charVal] at C;
    have St : s = t := by
      have K : (-1 : ℤ) ^ s.toAdd.val = (-1) ^ t.toAdd.val := C;
      exact
        (by decide +kernel :
            ∀ s t : Multiplicative (ZMod 2),
              (-1 : ℤ) ^ s.toAdd.val = (-1) ^ t.toAdd.val → s = t)
          _ _ K
    subst t;
    have G : (two a b) ^ v.toAdd.val = (two a b) ^ w.toAdd.val :=
      mul_left_cancel
        (show
          (-1 : (ZMod (n a b))ˣ) ^ s.toAdd.val * (two a b) ^ v.toAdd.val =
            (-1) ^ s.toAdd.val * (two a b) ^ w.toAdd.val
          from H);
    have V := (pow_eq_pow_iff_modEq.mp G); rw [tu] at V;
    have J := V.eq_of_lt_of_lt (ZMod.val_lt v.toAdd) (ZMod.val_lt w.toAdd);
    exact Prod.ext rfl (ZMod.val_injective _ J)
  · rw [Fintype.card_prod, ZMod.card_units_eq_totient, phi];
    simp [Fintype.card_multiplicative, ZMod.card]

private lemma halfPow (q d : ℕ) [NeZero q] [Fact (2 < q)] [IsCyclic (ZMod q)ˣ] (d0 : 0 < d)
    (g : (ZMod q)ˣ) (H : orderOf g = 2 * d) : g ^ d = -1 := by
  classical
  let s : Finset (ZMod q)ˣ := Finset.univ.filter (fun x ↦ x ^ 2 = 1)
  have N : (-1 : (ZMod q)ˣ) ≠ 1 := fun h ↦ ZMod.neg_one_ne_one (congrArg Units.val h)
  have S : s = {1, -1} := by
    apply Finset.eq_of_superset_of_card_ge
    · intro x K; simp only [Finset.mem_insert, Finset.mem_singleton] at K;
      rcases K with rfl | rfl <;> simp [s]
    · rw [Finset.card_pair N.symm]; exact IsCyclic.card_pow_eq_one_le (by decide)
  have G : g ^ d ∈ s := by
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_⟩;
    rw [← pow_mul, mul_comm, ← H, pow_orderOf_eq_one]
  rw [S, Finset.mem_insert, Finset.mem_singleton] at G; apply G.resolve_left; intro Z;
  have W := orderOf_dvd_of_pow_eq_one Z; rw [H] at W; have := Nat.le_of_dvd d0 W; omega

private lemma half3 (a : ℕ) : (2 : ZMod (A a)) ^ (3 ^ a) = -1 := by
  let g := ZMod.unitOfCoprime 2 ((by decide : Nat.Coprime 2 3).pow_right (a + 1));
  have ord : orderOf g = 2 * 3 ^ a := by rw [← orderOf_units]; exact o3 a
  let big : Fact (2 < A a) :=
    ⟨lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_self_pow (by omega : a + 1 ≠ 0) _)⟩;
  let cyc : IsCyclic (ZMod (A a))ˣ :=
    ZMod.isCyclic_units_of_prime_pow _ Nat.prime_three (by decide) _;
  exact congrArg Units.val (halfPow (A a) (3 ^ a) (by positivity) g ord)

private lemma half5 (b : ℕ) : (2 : ZMod (B b)) ^ (2 * 5 ^ b) = -1 := by
  let g := ZMod.unitOfCoprime 2 ((by decide : Nat.Coprime 2 5).pow_right (b + 1));
  have ord : orderOf g = 2 * (2 * 5 ^ b) := by
    rw [← orderOf_units];
    change orderOf (2 : ZMod (B b)) = _; rw [o5]; dsimp [h]; ring
  let big : Fact (2 < B b) :=
    ⟨lt_of_lt_of_le (by decide : 2 < 5) (Nat.le_self_pow (by omega : b + 1 ≠ 0) _)⟩;
  let cyc : IsCyclic (ZMod (B b))ˣ :=
    ZMod.isCyclic_units_of_prime_pow _ (by decide) (by decide) _;
  exact congrArg Units.val (halfPow (B b) (2 * 5 ^ b) (by positivity) g ord)

private lemma reconstruct (a b : ℕ) (v : I a b) (u w : ℕ) :
    let s := v.1.toAdd.val;
    let t := v.2.toAdd.val;
    let x := (code a b v).val
    ((ZMod.castHom (dvd_mul_right (A a) (B b)) _ x : ZMod (A a)) = 2 ^ u ∧
        (ZMod.castHom (dvd_mul_left (B b) (A a)) _ x : ZMod (B b)) = 2 ^ w) ↔
      (u ≡ t + s * 3 ^ a [MOD m a] ∧ w ≡ t + s * (2 * 5 ^ b) [MOD h b]) :=
  by
  intro s t x; unfold x; rw [cv];
  simp only [map_mul, map_pow, map_neg, map_one, map_ofNat];
  rw [← half3, ← half5, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add];
  have H3 : IsOfFinOrder (2 : ZMod (A a)) :=
    orderOf_pos_iff.mp ((o3 a) ▸ (by positivity : 0 < m a));
  have H5 : IsOfFinOrder (2 : ZMod (B b)) :=
    orderOf_pos_iff.mp ((o5 b) ▸ (by positivity : 0 < h b));
  rw [H3.pow_eq_pow_iff_modEq, H5.pow_eq_pow_iff_modEq, o3, o5];
  constructor <;> rintro ⟨L, R⟩ <;> constructor <;>
    first
    | simpa only [Nat.mul_comm, Nat.add_comm] using L.symm
    | simpa only [Nat.mul_comm, Nat.add_comm] using R.symm

private lemma parity (a b s t u w : ℕ) (S : s < 2) (H : u ≡ t + s * 3 ^ a [MOD m a])
    (J : w ≡ t + s * (2 * 5 ^ b) [MOD h b]) : s = (u + w) % 2 := by
  have U := H.of_dvd (dvd_mul_right 2 (3 ^ a));
  have V := J.of_dvd (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) (5 ^ b));
  have E : 3 ^ a % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  change u % 2 = (t + s * 3 ^ a) % 2 at U; change w % 2 = (t + s * (2 * 5 ^ b)) % 2 at V;
  rw [Nat.add_mod, Nat.mul_mod, E, mul_one] at U;
  rw [show s * (2 * 5 ^ b) = 2 * (s * 5 ^ b) by ring, Nat.add_mul_mod_self_left] at V; omega

end
end SignedBinary
open SignedBinary

/-- **Signed binary logarithms modulo powers of three and five.**

Every unit modulo $3^{a+1}5^{b+1}$ has a unique expression as a sign times a power of two,
with the exponent taken modulo $4\cdot3^a5^b$. The product of the two quadratic characters
at three and at five determines the sign. For a negative sign, subtract half the local
order from each local logarithm before combining the two congruences. The sign exponent
is the parity of the difference of the local logarithms.

Source: Victor Shoup, [A Computational Introduction to Number Theory and Algebra](https://shoup.net/ntb/ntb-v2.pdf#page=153),
second edition, Examples 6.26 and 6.60–61, pp. 135 and 157, and §11.2.1, p. 329.
The coordinates for all positive powers of three and five are derived here. -/
public theorem signed_binary_logarithms_at_powers_of_three_and_five (a b : ℕ) :
    let five : Fact (Nat.Prime 5) := ⟨by decide⟩;
    let A := 3 ^ (a + 1);
    let B := 5 ^ (b + 1);
    let n := A * B;
    let L := 4 * 3 ^ a * 5 ^ b
    orderOf (2 : ZMod A) = 2 * 3 ^ a ∧
      orderOf (2 : ZMod B) = 4 * 5 ^ b ∧
        orderOf (2 : ZMod n) = L ∧
          ∃ f : (Multiplicative (ZMod 2) × Multiplicative (ZMod L)) ≃* (ZMod n)ˣ,
            ∀ v,
              let s := v.1.toAdd.val;
              let t := v.2.toAdd.val;
              let x := (f v).val
              x = (-1) ^ s * 2 ^ t ∧
                quadraticChar (ZMod 3) (x.cast : ZMod 3) *
                      quadraticChar (ZMod 5) (x.cast : ZMod 5) =
                    (-1 : ℤ) ^ s ∧
                  ∀ u w : ℕ,
                    ((x.cast : ZMod A) = 2 ^ u ∧ (x.cast : ZMod B) = 2 ^ w ↔
                        (u ≡ t + s * 3 ^ a [MOD 2 * 3 ^ a] ∧
                          w ≡ t + s * (2 * 5 ^ b) [MOD 4 * 5 ^ b])) ∧
                      ((x.cast : ZMod A) = 2 ^ u →
                        (x.cast : ZMod B) = 2 ^ w → s = (u + w) % 2) :=
  by
  intro five A B n L;
  refine ⟨o3 a, o5 b, go a b, MulEquiv.ofBijective (code a b) (bij a b), ?_⟩; intro v s t x;
  refine ⟨cv _ _ _, charVal _ _ _, ?_⟩; intro u w; have H := reconstruct a b v u w;
  refine ⟨H, fun U W ↦ ?_⟩; obtain ⟨T, J⟩ := H.mp ⟨U, W⟩;
  exact parity a b s t u w (ZMod.val_lt _) T J

end MetaMathlibExt
