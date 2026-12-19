/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

/-! # Iterating a Gaussian multiplier at the split prime forty-one -/
namespace MetaMathlibExt
namespace FortyOneOrbits
private abbrev m (k : ℕ) :=
  41 ^ k

private abbrev F (k : ℕ) :=
  ZMod (m k)

private abbrev G :=
  GaussianInt

private abbrev I (k : ℕ) : Ideal G :=
  Ideal.span {((m k : ℕ) : G)}

private abbrev Q (k : ℕ) :=
  G ⧸ I k

private abbrev g : G :=
  ⟨14, 3⟩

private abbrev act (k : ℕ) : Q k :=
  Ideal.Quotient.mk _ g

private lemma root (k : ℕ) :
    ∃ r : ℤ, (1681 : ℤ) ∣ r - 1303 ∧ (41 : ℤ) ^ (k + 2) ∣ r ^ 2 + 1 := by
  induction k with
  | zero => exact ⟨1303, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨r, ⟨t, T⟩, ⟨u, U⟩⟩ := ih; let z := r + 16 * (r ^ 2 + 1);
    have A : (41 : ℤ) ∣ 1 + 32 * r + 256 * (r ^ 2 + 1) := by
      rw [show r = 1303 + 1681 * t by linarith];
      use 10601977 + 27353888 * t + 17643776 * t ^ 2; ring
    obtain ⟨a, A⟩ := A; refine ⟨z, ⟨t + 16 * 41 ^ k * u, ?_⟩, ⟨u * a, ?_⟩⟩
    · dsimp [z]; rw [U, pow_add]; linear_combination T
    · dsimp [z]; rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ];
      linear_combination (1 + 32 * r + 256 * (r ^ 2 + 1)) * U + 41 ^ (k + 2) * u * A

private def hom (k : ℕ) (r : F k) (h : r ^ 2 = -1) : G →+* F k :=
  Zsqrtd.lift ⟨r, by simpa [pow_two] using h⟩

private lemma equiv (k : ℕ) (r : ℤ) (H : (41 : ℤ) ^ k ∣ r ^ 2 + 1) :
    ∃ e : Q k ≃+* (F k × F k),
      ∀ a b : ℤ,
        e (Ideal.Quotient.mk _ (⟨a, b⟩ : G)) = ((a : F k) - r * b, (a : F k) + r * b) := by
  let R : F k := (r : F k);
  have h : R ^ 2 = -1 := by
    have z : (((r ^ 2 + 1 : ℤ) : F k)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (by exact_mod_cast H);
    push_cast at z; linear_combination z
  let q : G →+* F k × F k := (hom k (-R) (by simpa using h)).prod (hom k R h)
  have eq (a b : ℤ) : q (⟨a, b⟩ : G) = ((a : F k) - R * b, (a : F k) + R * b) := by
    apply Prod.ext <;> dsimp [q, hom, Zsqrtd.lift] <;> ring
  have inv2 : IsUnit (2 : F k) := by
    change IsUnit ((2 : ℕ) : F k);
    apply (ZMod.isUnit_iff_coprime ..).mpr; exact (by decide : Nat.Coprime 2 41).pow_right k
  let two := inv2.unit; have vv : (two : F k) = 2 := inv2.unit_spec
  have sur : Function.Surjective q := by
    rintro ⟨x, y⟩; obtain ⟨a, A⟩ := ZMod.intCast_surjective ((x + y) * (↑two⁻¹ : F k));
    obtain ⟨b, B⟩ := ZMod.intCast_surjective ((x - y) * R * (↑two⁻¹ : F k)); use ⟨a, b⟩;
    rw [eq, A, B]; apply Prod.ext <;> dsimp
    all_goals have tt : (2 : F k) * (↑two⁻¹ : F k) = 1 := vv ▸ Units.mul_inv two
    · linear_combination x * tt - (x - y) * (↑two⁻¹ : F k) * h
    · linear_combination y * tt + (x - y) * (↑two⁻¹ : F k) * h
  have ker : RingHom.ker q = I k := by
    apply le_antisymm
    · rintro ⟨a, b⟩ H; change q (⟨a, b⟩ : G) = 0 at H; rw [eq] at H;
      have x : ((a : F k) - R * b) = 0 := congrArg Prod.fst H;
      have y : ((a : F k) + R * b) = 0 := congrArg Prod.snd H
      have a0 : (a : F k) = 0 := inv2.mul_right_eq_zero.mp (by linear_combination x + y);
      have b0 : (b : F k) = 0 := by
        have b' : R * b = 0 := by rw [a0, zero_add] at y; exact y
        linear_combination -R * b' + (b : F k) * h
      obtain ⟨u, U⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp a0;
      obtain ⟨v, V⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp b0;
      apply Ideal.mem_span_singleton.mpr; use ⟨u, v⟩;
      apply Zsqrtd.ext <;>
          simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast,
            mul_zero, zero_mul, add_zero] <;>
        assumption
    · apply Ideal.span_le.mpr; apply Set.singleton_subset_iff.mpr;
      change q ((m k : ℕ) : G) = 0; rw [map_natCast];
      apply Prod.ext <;> exact ZMod.natCast_self _
  let e : Q k ≃+* (F k × F k) :=
    (Ideal.quotEquivOfEq ker.symm).trans (RingHom.quotientKerEquivOfSurjective sur);
  exact ⟨e, eq⟩

private instance fortyOnePrime : Fact (Nat.Prime 41) :=
  ⟨by decide⟩

private lemma cop41 {a : ℤ} (H : (a : ZMod 41) ≠ 0) : IsCoprime (41 : ℤ) a :=
  (ZMod.isUnit_intCast_iff_isCoprime a 41).mp (isUnit_iff_ne_zero.mpr H)

private lemma recur {k : ℕ} (u : F k) (a : ℤ) (i d : ℕ) :
    (a : F k) ^ (i + d) * u = (a : F k) ^ i * u ↔ (addOrderOf u : ℤ) ∣ a ^ i * (a ^ d - 1) :=
  by
  rw [addOrderOf_dvd_iff_zsmul_eq_zero, zsmul_eq_mul]; push_cast; rw [pow_add];
  constructor <;> intro H <;> linear_combination H

private lemma special (r : ℤ) (H : (1681 : ℤ) ∣ r - 1303) :
    (∃ a : ℤ, 14 - 3 * r = 41 * a ∧ (a : ZMod 41) ≠ 0) ∧
      (∃ b : ℤ, (14 + 3 * r) ^ 40 = 1 + 41 * b ∧ (b : ZMod 41) ≠ 0) ∧
        ((14 + 3 * r : ℤ) : ZMod 41) = 28 := by
  obtain ⟨t, T⟩ := H; have E : r = 1303 + 1681 * t := by linarith
  have hh : ((14 + 3 * r : ℤ) : ZMod 1681) = 561 := by
    rw [E]; push_cast;
    rw [show (1681 : ZMod 1681) = 0 by decide]; norm_num; decide +kernel
  have D : ((14 + 3 * r : ℤ) : ZMod 1681) ^ 40 = 83 := by rw [hh]; decide +kernel
  have M : (1681 : ℤ) ∣ (14 + 3 * r) ^ 40 - 83 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by rw [Int.cast_sub, Int.cast_pow, D]; decide)
  obtain ⟨b, B⟩ := M;
  refine
    ⟨⟨-95 - 123 * t, by rw [E]; ring, by
        push_cast; rw [show (123 : ZMod 41) = 0 by decide];
        norm_num; decide⟩,
      ⟨2 + 41 * b, by linarith, by
        push_cast; rw [show (41 : ZMod 41) = 0 by decide];
        norm_num; decide⟩,
      ?_⟩;
  rw [E]; push_cast; rw [show (1681 : ZMod 41) = 0 by decide]; norm_num; decide

private def period : ℕ → ℕ
  | 0 => 1
  | s + 1 => 40 * 41 ^ s

private lemma periodic (r : ℤ) (H : (1681 : ℤ) ∣ r - 1303) (s d : ℕ) :
    (41 : ℤ) ^ s ∣ (14 + 3 * r) ^ d - 1 ↔ period s ∣ d := by
  cases s with
  | zero => simp [period]
  | succ s =>
    obtain ⟨_, ⟨b, B, b0⟩, red⟩ := special r H; let z := 14 + 3 * r;
    have mod1 (l : ℕ) : (41 : ℤ) ^ l ∣ z ^ d - 1 ↔ (z : F l) ^ d = 1 := by
      have eq : ((m l : ℕ) : ℤ) = 41 ^ l := by simp [m]
      rw [← eq, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero
    have one (j : ℕ) : ((z : F (s + 1)) ^ 40) ^ j = 1 ↔ 41 ^ s ∣ j := by
      rw [← orderOf_dvd_iff_pow_eq_one];
      have b' : ¬(41 : ℤ) ∣ b := fun t ↦ b0 ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr t);
      have E : ((z : F (s + 1)) ^ 40) = 1 + 41 * (b : F (s + 1)) := by
        simpa only [Int.cast_pow, Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_ofNat,
          z] using congrArg (fun t : ℤ ↦ (t : F (s + 1))) B
      rw [E];
      exact
        Iff.of_eq
          (congrArg (· ∣ j)
            (ZMod.orderOf_one_add_mul_prime (p := 41) (by decide) (by decide) b b' s))
    constructor
    · intro D;
      have h : (41 : ℤ) ∣ z ^ d - 1 := (dvd_pow_self _ (by omega : s + 1 ≠ 0)).trans D;
      have m := (mod1 1).mp (by simpa using h); change (z : ZMod 41) ^ d = 1 at m;
      rw [show (z : ZMod 41) = 28 from red] at m
      have c : 40 ∣ d := by
        have Q := orderOf_dvd_of_pow_eq_one m;
        have ord : orderOf (28 : ZMod 41) = 40 := by
          apply orderOf_eq_of_pow_and_pow_div_prime (by decide); intro p P D;
          have B := Nat.le_of_dvd (by decide) D;
          exact
            (by decide +kernel :
                ∀ a : Fin 41, a.val.Prime → a.val ∣ 40 → (28 : ZMod 41) ^ (40 / a.val) ≠ 1)
              ⟨p, by omega⟩ P D
        simpa [ord] using Q
      obtain ⟨j, J⟩ := c; have F : (z : F (s + 1)) ^ d = 1 := (mod1 _).mp D;
      rw [J, pow_mul] at F; obtain ⟨t, T⟩ := (one j).mp F;
      exact ⟨t, by rw [J, T]; simp [period, mul_assoc]⟩
    · rintro ⟨j, J⟩; apply (mod1 _).mpr; rw [J];
      change (z : F (s + 1)) ^ (40 * 41 ^ s * j) = 1; rw [mul_assoc, pow_mul];
      exact (one _).mpr (dvd_mul_right ..)

private lemma factorDvd {c n d : ℤ} (C : IsCoprime n c) : n ∣ c * d ↔ n ∣ d :=
  ⟨C.dvd_of_dvd_mul_left, fun h ↦ dvd_mul_of_dvd_right h _⟩

private lemma leftSide (r : ℤ) (H : (1681 : ℤ) ∣ r - 1303) (t i d : ℕ) (D : 0 < d) :
    (41 : ℤ) ^ t ∣ (14 - 3 * r) ^ i * ((14 - 3 * r) ^ d - 1) ↔ t ≤ i := by
  obtain ⟨⟨a, A, a0⟩, _, _⟩ := special r H; rw [A, mul_pow 41 a i]
  have U : IsCoprime ((41 : ℤ) ^ t) (((41 * a) ^ d - 1) * a ^ i) := by
    apply IsCoprime.mul_right
    · apply IsCoprime.pow_left; apply cop41; push_cast
      rw [show (41 : ZMod 41) = 0 by decide, zero_mul, zero_pow D.ne', zero_sub]; decide
    · exact (cop41 a0).pow_left.pow_right
  rw [show (41 : ℤ) ^ i * a ^ i * ((41 * a) ^ d - 1) = (((41 * a) ^ d - 1) * a ^ i) * 41 ^ i
      by ring,
    factorDvd U];
  exact_mod_cast (Nat.pow_dvd_pow_iff_le_right (x := 41) (k := t) (l := i) (by decide))

private lemma rightSide (r : ℤ) (H : (1681 : ℤ) ∣ r - 1303) (s i d : ℕ) :
    (41 : ℤ) ^ s ∣ (14 + 3 * r) ^ i * ((14 + 3 * r) ^ d - 1) ↔ period s ∣ d := by
  obtain ⟨_, _, E⟩ := special r H;
  have n : ((14 + 3 * r : ℤ) : ZMod 41) ≠ 0 := E ▸ (by decide : (28 : ZMod 41) ≠ 0);
  rw [factorDvd (cop41 n).pow_left.pow_right]; exact periodic r H s d

private lemma shell (k t : ℕ) (T : t ≤ k) :
    Nat.card { a : F k // addOrderOf a = 41 ^ t } = (41 ^ t).totient := by
  classical rw [Nat.card_eq_fintype_card, Fintype.card_subtype];
  apply IsAddCyclic.card_addOrderOf_eq_totient; rw [ZMod.card]; exact pow_dvd_pow 41 T

private lemma part {k : ℕ} (x : F k) : ∃ t ≤ k, addOrderOf x = 41 ^ t := by
  apply (Nat.dvd_prime_pow (by decide : Nat.Prime 41)).mp; have D := addOrderOf_dvd_natCard x;
  rwa [Nat.card_zmod] at D

private lemma orbit (k : ℕ) :
    ∃ (r : ℤ) (e : Q k ≃+* (F k × F k)),
      (1681 : ℤ) ∣ r - 1303 ∧
        (41 : ℤ) ^ k ∣ r ^ 2 + 1 ∧
          (∀ a b : ℤ,
              e (Ideal.Quotient.mk _ (⟨a, b⟩ : G)) = ((a : F k) - r * b, (a : F k) + r * b)) ∧
            (∀ x : Q k,
                ∃ t ≤ k, ∃ s ≤ k, addOrderOf (e x).1 = 41 ^ t ∧ addOrderOf (e x).2 = 41 ^ s) ∧
              (∀ x : Q k,
                  ∀ t s : ℕ,
                    addOrderOf (e x).1 = 41 ^ t →
                      addOrderOf (e x).2 = 41 ^ s →
                        ∀ i d : ℕ,
                          0 < d →
                            ((act k) ^ (i + d) * x = (act k) ^ i * x ↔
                              t ≤ i ∧ period s ∣ d)) ∧
                (∀ t ≤ k,
                  ∀ s ≤ k,
                    Nat.card
                        { x : Q k //
                          addOrderOf (e x).1 = 41 ^ t ∧ addOrderOf (e x).2 = 41 ^ s } =
                      (41 ^ t).totient * (41 ^ s).totient) := by
  obtain ⟨r, H, F0⟩ := root k;
  have R : (41 : ℤ) ^ k ∣ r ^ 2 + 1 := (pow_dvd_pow _ (by omega : k ≤ k + 2)).trans F0;
  obtain ⟨e, E⟩ := equiv k r R
  refine ⟨r, e, H, R, E, ?_, ?_, ?_⟩
  · intro x; obtain ⟨t, T, A⟩ := part (e x).1; obtain ⟨s, S, B⟩ := part (e x).2;
    exact ⟨t, T, s, S, A, B⟩
  · intro x t s T S i d D;
    have V : e (act k) = (((14 - 3 * r : ℤ) : F k), ((14 + 3 * r : ℤ) : F k)) := by
      rw [show e (act k) = _ from E 14 3]; push_cast; apply Prod.ext <;> dsimp <;> ring
    rw [← e.injective.eq_iff, map_mul, map_mul, map_pow, map_pow, V, Prod.ext_iff];
    change
      (((14 - 3 * r : ℤ) : F k) ^ (i + d) * (e x).1 = ((14 - 3 * r : ℤ) : F k) ^ i * (e x).1 ∧
          ((14 + 3 * r : ℤ) : F k) ^ (i + d) * (e x).2 =
            ((14 + 3 * r : ℤ) : F k) ^ i * (e x).2) ↔
        _;
    rw [recur (e x).1 (14 - 3 * r) i d, recur (e x).2 (14 + 3 * r) i d, T, S, Nat.cast_pow,
      Nat.cast_pow];
    exact and_congr (leftSide r H t i d D) (rightSide r H s i d)
  · intro t T s S;
    let v :=
      (e.toEquiv.subtypeEquiv (p := fun x ↦
            addOrderOf (e x).1 = 41 ^ t ∧ addOrderOf (e x).2 = 41 ^ s) (q := fun x ↦
            addOrderOf x.1 = 41 ^ t ∧ addOrderOf x.2 = 41 ^ s) fun _ ↦ Iff.rfl).trans
        (Equiv.subtypeProdEquivProd (p := fun a : F k ↦ addOrderOf a = 41 ^ t) (q :=
          fun a : F k ↦ addOrderOf a = 41 ^ s));
    rw [Nat.card_congr v, Nat.card_prod, shell k t T, shell k s S]

private lemma length_eq (s : ℕ) : period s = (41 ^ s).totient := by
  cases s with
  | zero => simp [period]
  | succ s => rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 41)]; exact mul_comm ..

private lemma len_pos (s : ℕ) : 0 < period s := by
  rw [length_eq];
  exact Nat.totient_pos.mpr (by positivity)

private lemma len_inj : Function.Injective period := by
  intro i j H; cases i <;> cases j
  · rfl
  · simp only [period] at H; have := Nat.pow_pos (by decide : 0 < 41) (n := ‹ℕ›); omega
  · simp only [period] at H; have := Nat.pow_pos (by decide : 0 < 41) (n := ‹ℕ›); omega
  · simp only [period, Nat.mul_right_inj (by decide : (40 : ℕ) ≠ 0),
      Nat.pow_right_inj (by decide : 1 < 41)] at H;
    omega

private abbrev layer {k : ℕ} (s : ℕ) (x : Q k) :=
  ∀ d : ℕ, 0 < d → ((act k) ^ d * x = x ↔ period s ∣ d)

private lemma cycle (k s : ℕ) (S : s ≤ k) :
    ∃ x : Q k,
      layer s x ∧ ∀ y : Q k, layer s y ↔ ∃ j : Fin (period s), (act k) ^ j.val * x = y := by
  classical
  obtain ⟨_, e, _, _, _, F, H, C⟩ := orbit k
  have tag (x : Q k) :
    layer s x ↔ addOrderOf (e x).1 = 41 ^ 0 ∧ addOrderOf (e x).2 = 41 ^ s := by
    obtain ⟨t, _, j, _, T, J⟩ := F x;
    have V (d : ℕ) (D : 0 < d) : (act k) ^ d * x = x ↔ t = 0 ∧ period j ∣ d := by
      simpa using H x t j T J 0 d D
    constructor
    · intro L; obtain ⟨rfl, h⟩ := (V _ (len_pos s)).mp ((L _ (len_pos s)).mpr dvd_rfl);
      have d : period s ∣ period j :=
        (L _ (len_pos j)).mp ((V _ (len_pos j)).mpr ⟨rfl, dvd_rfl⟩);
      have e := len_inj (Nat.dvd_antisymm h d); exact ⟨T, e ▸ J⟩
    · rintro ⟨T', S'⟩ d D; simpa using H x 0 s T' S' 0 d D
  let L : Type _ := { x : Q k // layer s x };
  have card : Nat.card L = period s := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight tag), C 0 (Nat.zero_le _) s S];
    simp [length_eq]
  have pos := Nat.card_pos_iff.mp (lt_of_lt_of_eq (len_pos _) card.symm);
  have : Finite L := pos.2; obtain ⟨x⟩ := pos.1
  have T := tag x.val |>.mp x.prop;
  have R (j d : ℕ) (D : 0 < d) :
    (act k) ^ (j + d) * x.val = (act k) ^ j * x.val ↔ period s ∣ d := by
    simpa using H x.val 0 s T.1 T.2 j d D
  let f (j : Fin (period s)) : L :=
    ⟨(act k) ^ j.val * x.val, fun d D ↦ by
      rw [← mul_assoc, ← pow_add, Nat.add_comm d j.val];
      exact R j.val d D⟩
  have inj : Function.Injective f := by
    intro i j h;
    have eq : (act k) ^ i.val * x.val = (act k) ^ j.val * x.val := congrArg Subtype.val h
    have le (a b : Fin (period s)) (e : (act k) ^ a.val * x.val = (act k) ^ b.val * x.val) :
      b.val ≤ a.val := by
      by_contra! Q;
      have h :=
        (R a.val (b.val - a.val) (by omega)).mp
          (by rw [Nat.add_sub_of_le Q.le]; exact e.symm);
      have := Nat.le_of_dvd (by omega) h; have := b.isLt; omega
    exact Fin.ext (Nat.le_antisymm (le j i eq.symm) (le i j eq))
  have bij : Function.Bijective f :=
    (Nat.bijective_iff_injective_and_card f).mpr ⟨inj, (Nat.card_fin _).trans card.symm⟩
  refine ⟨x.val, x.prop, ?_⟩; intro y; constructor
  · intro hy; obtain ⟨j, J⟩ := bij.2 ⟨y, hy⟩; exact ⟨j, congrArg Subtype.val J⟩
  · rintro ⟨j, rfl⟩; exact (f j).prop

end FortyOneOrbits
open FortyOneOrbits

/-- **Orbits of multiplication by fourteen plus three i modulo powers of forty-one.**

Fix $k\geq1$ and multiply repeatedly by $14+3i$ in the Gaussian integers modulo $41^k$.
There are two residue coordinates, obtained by sending $i$ to the two square roots of
$-1$, congruent to 9 and 32 modulo 41 in that order. Every pair of coordinates has
additive orders $41^t,41^s$ for $0\leq t,s\leq k$. Its preperiod is $t$ and its eventual
period is one if $s=0$ and $40\cdot41^{s-1}$ otherwise. Exactly
$\varphi(41^t)\varphi(41^s)$ points have these two indices. For each $s$ the periodic
points form one cycle: their number equals their period.

Source: Keith Conrad, [The Gaussian Integers](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/Zinotes.pdf#page=2),
Examples 2.1–2.2 and 4.5, pp. 2–3 and 7, gives divisibility by one of the conjugate
factors of 41 but not the other. The coordinate lift and all orbit lengths and counts
are derived here. -/
public theorem gaussian_orbits_fourteen_plus_three_i_at_forty_one (k : ℕ) (K : 0 < k) :
    let T := ZMod (41 ^ k);
    let I : Ideal GaussianInt := Ideal.span {((41 ^ k : ℕ) : GaussianInt)}
    let g := Ideal.Quotient.mk I (⟨14, 3⟩ : GaussianInt)
    ∃ (r : ℤ) (e : (GaussianInt ⧸ I) ≃+* (T × T)),
      (1681 : ℤ) ∣ r - 1303 ∧
        (41 : ℤ) ^ k ∣ r ^ 2 + 1 ∧
          (∀ a b : ℤ,
              e (Ideal.Quotient.mk I (⟨a, b⟩ : GaussianInt)) =
                ((a : T) - r * b, (a : T) + r * b)) ∧
            (∀ x : GaussianInt ⧸ I,
                ∃ t ≤ k, ∃ s ≤ k, addOrderOf (e x).1 = 41 ^ t ∧ addOrderOf (e x).2 = 41 ^ s) ∧
              (∀ x : GaussianInt ⧸ I,
                  ∀ t s : ℕ,
                    addOrderOf (e x).1 = 41 ^ t →
                      addOrderOf (e x).2 = 41 ^ s →
                        ∀ i d : ℕ,
                          0 < d →
                            (g ^ (i + d) * x = g ^ i * x ↔
                              t ≤ i ∧ (if s = 0 then 1 else 40 * 41 ^ (s - 1)) ∣ d)) ∧
                (∀ t ≤ k,
                    ∀ s ≤ k,
                      Nat.card
                          { x : GaussianInt ⧸ I //
                            addOrderOf (e x).1 = 41 ^ t ∧ addOrderOf (e x).2 = 41 ^ s } =
                        (41 ^ t).totient * (41 ^ s).totient) ∧
                  (∃ x : GaussianInt ⧸ I,
                    addOrderOf (e x).1 = 41 ∧ addOrderOf (e x).2 = 41) := by
  obtain ⟨r, e, H, R, E, F, G, C⟩ := orbit k; refine ⟨r, e, H, R, E, F, ?_, C, ?_⟩
  · intro x t s T S i d D; have H := G x t s T S i d D; cases s <;> simpa [period] using H
  · have T := C 1 K 1 K; rw [pow_one] at T;
    have pos := Nat.card_pos_iff.mp (lt_of_lt_of_eq (by decide +kernel) T.symm);
    obtain ⟨x⟩ := pos.1; exact ⟨x.val, x.prop⟩

/-- **One periodic cycle of each possible length at forty-one.**

Let $0\leq s\leq k$. Among the residues of Gaussian integers modulo $41^k$, all points of
exact period $\varphi(41^s)$ under multiplication by $14+3i$ lie on one cycle of that
length. This includes the fixed point at $s=0$. A point has that exact period precisely
when its positive return times are the multiples of $\varphi(41^s)$.

Source: Keith Conrad, [The Gaussian Integers](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/Zinotes.pdf#page=2),
Examples 2.1–2.2, gives the split factors relevant to the multiplier. The single-cycle
assertion follows by comparing the distinct iterates with the size of the periodic class. -/
public theorem single_cycles_gaussian_fourteen_plus_three_i (k s : ℕ) (S : s ≤ k) :
    let I : Ideal GaussianInt := Ideal.span {((41 ^ k : ℕ) : GaussianInt)};
    let g := Ideal.Quotient.mk I (⟨14, 3⟩ : GaussianInt)
    let L := (41 ^ s).totient;
    let belongs (z : GaussianInt ⧸ I) := ∀ d : ℕ, 0 < d → (g ^ d * z = z ↔ L ∣ d)
    ∃ x : GaussianInt ⧸ I,
      belongs x ∧ ∀ y : GaussianInt ⧸ I, belongs y ↔ ∃ j : Fin L, g ^ j.val * x = y :=
  by have h := cycle k s S; unfold layer at h; rw [length_eq] at h; exact h

end MetaMathlibExt
