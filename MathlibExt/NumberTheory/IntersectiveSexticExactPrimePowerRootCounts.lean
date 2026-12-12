/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic

/-!
# The exact local root counts of an intersective sextic
-/

namespace ZMod
open IntermediateField
open scoped IntermediateField
private abbrev F {R : Type*} [CommRing R] (x : R) :=
  (x ^ 2 - 13) * (x ^ 2 - 17) * (x ^ 2 - 221)

private noncomputable abbrev cnt (n : ℕ) :=
  Nat.card { x : ZMod n // F x = 0 }

private lemma crt {a b : ℕ} (h : a.Coprime b) : cnt (a * b) = cnt a * cnt b := by
  let e := ZMod.chineseRemainder h
  let f :
    { x : ZMod (a * b) // F x = 0 } ≃
      { x : ZMod a // F x = 0 } × { x : ZMod b // F x = 0 } :=
    (Equiv.subtypeEquiv e.toEquiv (p := fun x => F x = 0) (q := fun y =>
          F y.1 = 0 ∧ F y.2 = 0)
          (fun x => by
            rw [← e.injective.eq_iff]
            simp only [map_zero, map_mul, map_sub, map_pow, map_ofNat, Prod.ext_iff]
            rfl)).trans
      (Equiv.subtypeProdEquivProd (p := fun x : ZMod a => F x = 0) (q := fun x : ZMod b =>
        F x = 0))
  exact (Nat.card_congr f).trans (Nat.card_prod _ _)

private lemma castF (n : ℕ) (x : ℤ) : F (x : ZMod n) = 0 ↔ (n : ℤ) ∣ F x := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rfl

private lemma castSq (n d : ℕ) (x : ℤ) : (x : ZMod n) ^ 2 = d ↔ (n : ℤ) ∣ x ^ 2 - d := by
  rw [← sub_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rfl

private lemma preCount {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (P : ZMod a → Prop) :
    Nat.card { x : ZMod (b * a) // P (ZMod.castHom (dvd_mul_left a b) (ZMod a) x) } =
      b * Nat.card { x : ZMod a // P x } := by
  let f : ZMod (b * a) →+ ZMod a :=
    (ZMod.castHom (dvd_mul_left a b) (ZMod a)).toAddMonoidHom
  have onto : Function.Surjective f := ZMod.castHom_surjective (dvd_mul_left a b)
  have size := AddSubgroup.card_ker_mul_card_of_surjective onto
  rw [Nat.card_zmod, Nat.card_zmod] at size
  have ker : Nat.card f.ker = b := Nat.eq_of_mul_eq_mul_right ha size
  let e :
    { x : ZMod (b * a) // P (f x) } ≃
      (Σ y : { y : ZMod a // P y }, { x : ZMod (b * a) // f x = y.val }) :=
    { toFun := fun x => ⟨⟨f x.val, x.prop⟩, ⟨x.val, rfl⟩⟩,
      invFun := fun ⟨y, x⟩ => ⟨x.val, (congrArg P x.prop).mpr y.prop⟩,
      left_inv := fun _ => rfl,
      right_inv := by rintro ⟨⟨y, hy⟩, ⟨x, hx⟩⟩; change f x = y at hx; subst y; rfl }
  let _sexticPosBase : NeZero a := ⟨ha.ne'⟩
  let _sexticPosComposite : NeZero (b * a) := ⟨(Nat.mul_pos hb ha).ne'⟩
  classical
  have fiber (y : ZMod a) : Nat.card { x : ZMod (b * a) // f x = y } = b :=
    (Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective onto y)).trans ker
  change Nat.card { x : ZMod (b * a) // P (f x) } = _
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [fiber, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]
  exact mul_comm _ _

private lemma dyadicDvd (k : ℕ) (x : ℤ) :
    (2 : ℤ) ^ (k + 7) ∣ F x ↔ (2 : ℤ) ^ (k + 3) ∣ x ^ 2 - 17 := by
  have eight : (x ^ 2) % 8 = 0 ∨ (x ^ 2) % 8 = 1 ∨ (x ^ 2) % 8 = 4 := by
    have h := Int.emod_nonneg x (by decide : (8 : ℤ) ≠ 0)
    have hh := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 8); rw [sq, Int.mul_emod]
    interval_cases (x % 8) <;> decide
  by_cases odd : x ^ 2 % 8 = 1
  · let a : ℤ := (x ^ 2 - 13) / 4; let c : ℤ := (x ^ 2 - 221) / 4
    have ha : x ^ 2 - 13 = 4 * a := by dsimp [a]; omega
    have hc : x ^ 2 - 221 = 4 * c := by dsimp [c]; omega
    have oa : ¬(2 : ℤ) ∣ a := by dsimp [a]; omega
    have oc : ¬(2 : ℤ) ∣ c := by dsimp [c]; omega
    have fact : F x = 16 * ((a * c) * (x ^ 2 - 17)) := by dsimp [F]; rw [ha, hc]; ring
    rw [fact, show k + 7 = 4 + (k + 3) by omega, pow_add, show (2 : ℤ) ^ 4 = 16 by decide,
      mul_dvd_mul_iff_left (by decide : (16 : ℤ) ≠ 0)]
    exact
      ⟨Int.prime_two.pow_dvd_of_dvd_mul_left _
          (fun h => (Int.prime_two.dvd_mul.mp h).elim oa oc),
        fun h => h.trans (dvd_mul_left _ _)⟩
  · have n2 : ¬(2 : ℤ) ∣ F x := by dsimp [F]; simp only [Int.prime_two.dvd_mul]; omega
    have n3 : ¬(2 : ℤ) ∣ x ^ 2 - 17 := by omega
    exact
      iff_of_false (fun h => n2 ((dvd_pow_self _ (by omega : k + 7 ≠ 0)).trans h))
        (fun h => n3 ((dvd_pow_self _ (by omega : k + 3 ≠ 0)).trans h))

private lemma dyadic (k : ℕ)
    (sqroot :
      ∀ j : ℕ, 3 ≤ j → Nat.card { x : ZMod (2 ^ j) // x ^ 2 = (17 : ZMod (2 ^ j)) } = 4) :
    cnt (2 ^ (k + 1)) = min (2 ^ k) 64 := by
  by_cases small : k < 6
  · interval_cases k <;> rw [cnt, Nat.card_eq_fintype_card, Fintype.card_subtype] <;>
      decide +kernel
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ k by omega)
    have modEq : 2 ^ (6 + j + 1) = 16 * 2 ^ (j + 3) := by
      rw [show 6 + j + 1 = 4 + (j + 3) by omega, pow_add]; rfl
    have high : 64 ≤ 2 ^ (6 + j) :=
      calc
        64 = 2 ^ 6 := by decide
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    rw [min_eq_right high, modEq]; let h := dvd_mul_left (2 ^ (j + 3)) 16
    let f := ZMod.castHom h (ZMod (2 ^ (j + 3)))
    have equiv (x : ZMod (16 * 2 ^ (j + 3))) :
      F x = 0 ↔ (f x) ^ 2 = (17 : ZMod (2 ^ (j + 3))) := by
      obtain ⟨y, rfl⟩ := ZMod.intCast_surjective x; rw [map_intCast, castF]
      change _ ↔ (y : ZMod (2 ^ (j + 3))) ^ 2 = ((17 : ℕ) : ZMod (2 ^ (j + 3)))
      rw [castSq]; push_cast; convert dyadicDvd j y using 2; ring
    rw [show
        cnt (16 * 2 ^ (j + 3)) =
          Nat.card
            { x : ZMod (16 * 2 ^ (j + 3)) // (f x) ^ 2 = (17 : ZMod (2 ^ (j + 3))) }
        from Nat.card_congr (Equiv.subtypeEquivRight equiv),
      preCount (a := 2 ^ (j + 3)) (b := 16) (by positivity) (by decide)
        (fun z => z ^ 2 = 17),
      sqroot _ (by omega)]

private abbrev Rts (n d : ℕ) :=
  { x : ZMod n // x ^ 2 = (d : ZMod n) }

private lemma ramStable (p d j : ℕ) (hp : p.Prime) (dmem : d = 13 ∨ d = 17)
    (base :
      ∀ z : ZMod (p ^ 3),
        F z = 0 →
          let x := ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p) z
          (d = 13 → x ^ 2 ≠ 17) ∧ (d = 17 → x ^ 2 ≠ 13) ∧ x ^ 2 ≠ 221) :
    cnt (p ^ (j + 3)) = Nat.card (Rts (p ^ (j + 3)) d) := by
  apply Nat.card_congr; apply Equiv.subtypeEquivRight; intro x
  obtain ⟨y, rfl⟩ := ZMod.intCast_surjective x; rw [castF, castSq]
  push_cast; have pi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  constructor
  · intro h
    have h3 : (p : ℤ) ^ 3 ∣ F y := (pow_dvd_pow _ (by omega : 3 ≤ j + 3)).trans h
    have hx := base (y : ZMod (p ^ 3)) ((castF ..).mpr (by push_cast; exact h3))
    simp only [map_intCast] at hx
    have nod (q : ℕ) (ne : (y : ZMod p) ^ 2 ≠ (q : ZMod p)) : ¬(p : ℤ) ∣ y ^ 2 - q :=
      fun e => ne ((castSq p q y).mpr e)
    have nc : ¬(p : ℤ) ∣ y ^ 2 - 221 := nod 221 hx.2.2
    have hab :=
      pi.pow_dvd_of_dvd_mul_left (j + 3) nc
        (show (p : ℤ) ^ (j + 3) ∣ (y ^ 2 - 221) * ((y ^ 2 - 13) * (y ^ 2 - 17)) from by
          simpa only [mul_comm (y ^ 2 - 221)] using h)
    rcases dmem with rfl | rfl
    · have nb := nod 17 (hx.1 rfl)
      exact
        pi.pow_dvd_of_dvd_mul_left (j + 3) nb (mul_comm (y ^ 2 - 13) (y ^ 2 - 17) ▸ hab)
    · exact pi.pow_dvd_of_dvd_mul_left (j + 3) (nod 13 (hx.2.1 rfl)) hab
  · intro h; rcases dmem with rfl | rfl
    · exact h.trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
    · exact h.trans ((dvd_mul_left _ _).trans (dvd_mul_right _ _))

private lemma ramBase (p d : ℕ) (cs : (p = 13 ∧ d = 17) ∨ (p = 17 ∧ d = 13)) :
    ∀ z : ZMod (p ^ 3),
      F z = 0 →
        let x := ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p) z
        (d = 13 → x ^ 2 ≠ 17) ∧ (d = 17 → x ^ 2 ≠ 13) ∧ x ^ 2 ≠ 221 := by
  intro z hz; obtain ⟨y, rfl⟩ := ZMod.intCast_surjective z; rw [map_intCast]
  have div := (castF _ y).mp hz
  have nz : (y : ZMod p) ≠ 0 := by
    intro zero
    obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp zero; subst y
    rcases cs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [F] at div <;> ring_nf at div <;>
      omega
  have red : F (y : ZMod p) = 0 :=
    (castF ..).mpr
      (by push_cast at div; exact (dvd_pow_self (p : ℤ) (by decide : 3 ≠ 0)).trans div)
  rcases cs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact
      (by decide +kernel :
          ∀ x : ZMod 13,
            x ≠ 0 →
              F x = 0 → (17 = 13 → x ^ 2 ≠ 17) ∧ (17 = 17 → x ^ 2 ≠ 13) ∧ x ^ 2 ≠ 221)
        _ nz red
  · exact
      (by decide +kernel :
          ∀ x : ZMod 17,
            x ≠ 0 →
              F x = 0 → (13 = 13 → x ^ 2 ≠ 17) ∧ (13 = 17 → x ^ 2 ≠ 13) ∧ x ^ 2 ≠ 221)
        _ nz red

private lemma ram (p d k : ℕ) (cs : (p = 13 ∧ d = 17) ∨ (p = 17 ∧ d = 13))
    (lifts : ∀ j : ℕ, Nat.card (Rts (p ^ (j + 3)) d) = 2) :
    cnt (p ^ (k + 1)) = if k = 0 then 3 else if k = 1 then p + 2 else 2 := by
  rcases k with _ | (_ | k)
  · rcases cs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rw [cnt, Nat.card_eq_fintype_card, Fintype.card_subtype] <;>
      decide +kernel
  · rcases cs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rw [cnt, Nat.card_eq_fintype_card, Fintype.card_subtype] <;>
      decide +kernel
  · have hp : p.Prime := by rcases cs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hd : d = 13 ∨ d = 17 := by tauto
    exact (ramStable p d k hp hd (ramBase p d cs)).trans (lifts k)

private lemma distinctGood (p : ℕ) (hp : p.Prime) (g : p ≠ 2 ∧ p ≠ 13 ∧ p ≠ 17) (x : ℤ) :
    ¬((p : ℤ) ∣ x ^ 2 - 13 ∧ (p : ℤ) ∣ x ^ 2 - 17) ∧
      ¬((p : ℤ) ∣ x ^ 2 - 13 ∧ (p : ℤ) ∣ x ^ 2 - 221) ∧
        ¬((p : ℤ) ∣ x ^ 2 - 17 ∧ (p : ℤ) ∣ x ^ 2 - 221) := by
  have pi := Nat.prime_iff_prime_int.mp hp
  have nottwo : ¬(p : ℤ) ∣ 2 := fun h =>
    g.1
      (Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two p
          (by exact_mod_cast h) |>.resolve_left
        hp.ne_one)
  have n13 : ¬(p : ℤ) ∣ 13 := fun h =>
    g.2.1
      ((Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 13) p
            (by exact_mod_cast h)).resolve_left
        hp.ne_one)
  have n17 : ¬(p : ℤ) ∣ 17 := fun h =>
    g.2.2
      ((Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 17) p
            (by exact_mod_cast h)).resolve_left
        hp.ne_one)
  have diff (a b : ℤ) (h : (p : ℤ) ∣ x ^ 2 - a ∧ (p : ℤ) ∣ x ^ 2 - b) : (p : ℤ) ∣ b - a :=
    by convert dvd_sub h.1 h.2 using 1; ring
  refine
    ⟨fun h => nottwo (pi.dvd_of_dvd_pow (show (p : ℤ) ∣ (2 : ℤ) ^ 2 from diff 13 17 h)),
      fun h => ?_, fun h => ?_⟩
  · have t : (p : ℤ) ∣ 2 ^ 4 * 13 := diff 13 221 h
    exact (pi.dvd_mul.mp t).elim (fun r => nottwo (pi.dvd_of_dvd_pow r)) n13
  · have t : (p : ℤ) ∣ (2 ^ 2 * 17) * 3 := diff 17 221 h
    rcases pi.dvd_mul.mp t with tt | th
    · exact (pi.dvd_mul.mp tt).elim (fun r => nottwo (pi.dvd_of_dvd_pow r)) n17
    · have three : p = 3 :=
        ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three p
              (by exact_mod_cast th)).resolve_left
          hp.ne_one)
      subst p; have hs : (x : ZMod 3) ^ 2 = (17 : ZMod 3) := (castSq 3 17 x).mpr h.1
      exact (by decide +kernel : ∀ z : ZMod 3, z ^ 2 ≠ 17) _ hs

open Classical in
private lemma goodCount (p k : ℕ) (hp : p.Prime) (g : p ≠ 2 ∧ p ≠ 13 ∧ p ≠ 17)
    (lift :
      ∀ d : ℕ,
        ¬p ∣ d →
          Nat.card (Rts (p ^ (k + 1)) d) = if IsSquare (d : ZMod p) then 2 else 0) :
    cnt (p ^ (k + 1)) =
      if IsSquare (13 : ZMod p) ∧ IsSquare (17 : ZMod p) then 6 else 2 := by
  classical
  let _sexticPrime : Fact p.Prime := ⟨hp⟩
  let _sexticPrimePow : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let a (x : ℤ) := x ^ 2 - 13; let b (x : ℤ) := x ^ 2 - 17; let c (x : ℤ) := x ^ 2 - 221
  let q := p ^ (k + 1)
  have pi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have pq : (p : ℤ) ∣ (q : ℤ) := by dsimp [q]; exact dvd_pow_self _ (by omega)
  let S (d : ℕ) : Finset (ZMod q) := Finset.univ.filter (fun x => x ^ 2 = (d : ZMod q))
  have mem (d : ℕ) (x : ℤ) : (x : ZMod q) ∈ S d ↔ (q : ℤ) ∣ x ^ 2 - d := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, castSq]
  have root (x : ℤ) :
    F (x : ZMod q) = 0 ↔
      ((x : ZMod q) ∈ S 13 ∨ (x : ZMod q) ∈ S 17 ∨ (x : ZMod q) ∈ S 221) := by
    rw [castF, mem, mem, mem]
    change (q : ℤ) ∣ a x * b x * c x ↔ (q : ℤ) ∣ a x ∨ (q : ℤ) ∣ b x ∨ (q : ℤ) ∣ c x
    obtain ⟨ab, ac, bc⟩ := distinctGood p hp g x; constructor
    · intro h
      have castq : (q : ℤ) = (p : ℤ) ^ (k + 1) := by simp [q]
      rw [castq] at h ⊢; by_cases ha : (p : ℤ) ∣ a x
      · have hb : ¬(p : ℤ) ∣ b x := fun t => ab ⟨ha, t⟩
        have hc : ¬(p : ℤ) ∣ c x := fun t => ac ⟨ha, t⟩
        exact
          Or.inl
            (pi.pow_dvd_of_dvd_mul_left _ (fun t => (pi.dvd_mul.mp t).elim hb hc)
              (by convert h using 1; ring))
      · have hh : (p : ℤ) ^ (k + 1) ∣ b x * c x :=
          pi.pow_dvd_of_dvd_mul_left _ ha (by rwa [← mul_assoc])
        by_cases hb : (p : ℤ) ∣ b x
        · exact
            Or.inr
              (Or.inl
                (pi.pow_dvd_of_dvd_mul_left _ (fun t => bc ⟨hb, t⟩)
                  (by rwa [mul_comm (c x) (b x)])))
        · exact Or.inr (Or.inr (pi.pow_dvd_of_dvd_mul_left _ hb hh))
    · rintro (h | h | h)
      · exact h.trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
      · exact h.trans ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
      · exact h.trans (dvd_mul_left _ _)
  have dis (d e : ℕ) (h : ∀ x : ℤ, ¬((p : ℤ) ∣ x ^ 2 - d ∧ (p : ℤ) ∣ x ^ 2 - e)) :
    Disjoint (S d) (S e) := by
    rw [Finset.disjoint_left]; rintro z hz he
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective z
    exact h x ⟨pq.trans ((mem d x).mp hz), pq.trans ((mem e x).mp he)⟩
  have n13 : ¬p ∣ 13 := fun h =>
    g.2.1 (((by decide : Nat.Prime 13).eq_one_or_self_of_dvd _ h).resolve_left hp.ne_one)
  have n17 : ¬p ∣ 17 := fun h =>
    g.2.2 (((by decide : Nat.Prime 17).eq_one_or_self_of_dvd _ h).resolve_left hp.ne_one)
  have n221 : ¬p ∣ 221 := fun h => (hp.dvd_mul.mp (show p ∣ 13 * 17 from h)).elim n13 n17
  have sc (d : ℕ) (hd : ¬p ∣ d) : (S d).card = if IsSquare (d : ZMod p) then 2 else 0 := by
    by_cases t : IsSquare (d : ZMod p) <;>
      simpa [t, Rts, Nat.card_eq_fintype_card, Fintype.card_subtype, S] using lift d hd
  have setEq : Finset.univ.filter (fun x : ZMod q => F x = 0) = S 13 ∪ (S 17 ∪ S 221) := by
    ext x; obtain ⟨y, rfl⟩ := ZMod.intCast_surjective x
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] using
      root y
  change Nat.card { x : ZMod q // F x = 0 } = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, setEq,
    Finset.card_union_of_disjoint
      (Finset.disjoint_union_right.mpr
        ⟨dis 13 17 (fun x => (distinctGood p hp g x).1),
          dis 13 221 (fun x => (distinctGood p hp g x).2.1)⟩),
    Finset.card_union_of_disjoint (dis 17 221 (fun x => (distinctGood p hp g x).2.2)),
    sc 13 n13, sc 17 n17, sc 221 n221]
  have nz (d : ℕ) (h : ¬p ∣ d) : (d : ZMod p) ≠ 0 := fun e =>
    h ((ZMod.natCast_eq_zero_iff ..).mp e)
  have char := map_mul (quadraticChar (ZMod p)) (13 : ZMod p) 17
  rw [show (13 : ZMod p) * 17 = 221 by norm_num] at char
  have A := quadraticChar_dichotomy (nz 13 n13)
  have B := quadraticChar_dichotomy (nz 17 n17)
  have test (d : ℕ) (nd : ¬p ∣ d) :
    IsSquare (d : ZMod p) ↔ quadraticChar (ZMod p) (d : ZMod p) = 1 :=
    (quadraticChar_one_iff_isSquare (nz d nd)).symm
  have T := test 13 n13; have U := test 17 n17; have V := test 221 n221
  change
    quadraticChar (ZMod p) ((221 : ℕ) : ZMod p) =
      quadraticChar (ZMod p) ((13 : ℕ) : ZMod p) *
        quadraticChar (ZMod p) ((17 : ℕ) : ZMod p) at char
  rcases A with h | h <;> rcases B with t | t <;> simp_all

private lemma notSqRat {n : ℕ} (hn : ¬IsSquare n) : ¬IsSquare (n : ℚ) := fun h =>
  hn (Rat.isSquare_natCast_iff.mp h)

private instance intersectiveThirteenNonSquare : Fact (¬IsSquare (13 : ℚ)) :=
  ⟨notSqRat (n := 13) (by decide +kernel)⟩

private abbrev KS :=
  QuadraticAlgebra ℚ 13 0

private lemma noSecond (x : KS) : x ^ 2 ≠ 17 := by
  intro eq; have r := congrArg QuadraticAlgebra.re eq
  have i := congrArg QuadraticAlgebra.im eq
  simp only [pow_two] at r i; norm_num at r i
  change x.re * x.re + 13 * x.im * x.im = 17 at r
  change x.re * x.im + x.im * x.re = 0 at i
  have z : x.re * x.im = 0 := by linarith
  rcases mul_eq_zero.mp z with h | h
  · have sq : IsSquare (221 : ℚ) := ⟨13 * x.im, by rw [h] at r; nlinarith⟩
    exact notSqRat (n := 221) (by decide +kernel) sq
  · have sq : IsSquare (17 : ℚ) := ⟨x.re, by rw [h] at r; linarith⟩
    exact notSqRat (n := 17) (by decide +kernel) sq

private lemma simpleDegree {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : ¬IsSquare n)
    {u : K} (us : u ^ 2 = n) : Module.finrank ℚ ℚ⟮u⟯ = 2 ∧ FiniteDimensional ℚ ℚ⟮u⟯ := by
  let f : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C (n : ℚ)
  have mon : f.Monic := Polynomial.monic_X_pow_sub_C _ (by decide : 2 ≠ 0)
  have ir : Irreducible f :=
    irreducible_X_pow_sub_C_of_prime Nat.prime_two
      (by intro r hr; exact notSqRat hn ⟨r, by simpa [pow_two] using hr.symm⟩)
  have root : Polynomial.aeval u f = 0 := by simp [f, us]
  have integ : _root_.IsIntegral ℚ u := ⟨f, mon, root⟩
  have me : minpoly ℚ u = f := (minpoly.eq_of_irreducible_of_monic ir root mon).symm
  exact
    ⟨by rw [adjoin.finrank integ, me]; exact Polynomial.natDegree_X_pow_sub_C _,
      adjoin.finiteDimensional integ⟩

private lemma fieldData {K : Type*} [Field K] [CharZero K] {u v : K} (us : u ^ 2 = 13)
    (vs : v ^ 2 = 17) :
    let L := ℚ⟮u⟯ ⊔ ℚ⟮v⟯
    Module.finrank ℚ L = 4 ∧ IsGalois ℚ L ∧ Nat.card (L ≃ₐ[ℚ] L) = 4 := by
  let A := ℚ⟮u⟯; let B := ℚ⟮v⟯; intro L
  obtain ⟨da, fa⟩ := simpleDegree (u := u) (n := 13) (by decide +kernel) (by exact us)
  obtain ⟨db, fb⟩ := simpleDegree (u := v) (n := 17) (by decide +kernel) (by exact vs)
  let _intersectiveQuadThirteen : Algebra.IsQuadraticExtension ℚ A := ⟨da⟩
  let _intersectiveQuadSeventeen : Algebra.IsQuadraticExtension ℚ B := ⟨db⟩
  have gal : IsGalois ℚ L := inferInstanceAs (IsGalois ℚ (A ⊔ B : IntermediateField ℚ K))
  have fin : FiniteDimensional ℚ L :=
    inferInstanceAs (FiniteDimensional ℚ (A ⊔ B : IntermediateField ℚ K))
  let f : KS →ₐ[ℚ] K := QuadraticAlgebra.lift ⟨u, by simp [Algebra.smul_def, ← sq, us]⟩
  have incl : A ≤ f.fieldRange :=
    IntermediateField.adjoin_simple_le_iff.mpr
      ⟨(⟨0, 1⟩ : KS), by change (0 : ℚ) • (1 : K) + (1 : ℚ) • u = u; simp⟩
  have outside : v ∉ A := by
    intro hv; obtain ⟨x, hx⟩ := incl hv; apply noSecond x
    apply f.injective; rw [map_pow, map_ofNat, hx, vs]
  have ub := finrank_sup_le A B
  change Module.finrank ℚ L ≤ Module.finrank ℚ A * Module.finrank ℚ B at ub
  rw [da, db] at ub
  have dvd := finrank_dvd_of_le_right (show A ≤ L from le_sup_left); rw [da] at dvd
  have lb : 2 < Module.finrank ℚ L := by
    by_contra! h
    have eq : A = L := IntermediateField.eq_of_le_of_finrank_le le_sup_left (da ▸ h)
    exact outside (eq ▸ (le_sup_right : B ≤ L) (mem_adjoin_simple_self ℚ v))
  have four : Module.finrank ℚ L = 4 := by omega
  exact ⟨four, gal, (IsGalois.card_aut_eq_finrank ℚ L).trans four⟩

private lemma klein {K : Type*} [Field K] [CharZero K] {u v : K} (us : u ^ 2 = 13)
    (vs : v ^ 2 = 17) :
    let L := ℚ⟮u⟯ ⊔ ℚ⟮v⟯
    IsKleinFour (L ≃ₐ[ℚ] L) := by
  intro L; obtain ⟨_, _, card⟩ := fieldData us vs
  have hu : u ∈ L := (show ℚ⟮u⟯ ≤ L from le_sup_left) (mem_adjoin_simple_self ℚ u)
  have hv : v ∈ L := (show ℚ⟮v⟯ ≤ L from le_sup_right) (mem_adjoin_simple_self ℚ v)
  have pow2 (f : L ≃ₐ[ℚ] L) : f ^ 2 = 1 := by
    let g := f ^ 2; let e : L ≃ₐ[ℚ] L := 1
    let M : IntermediateField ℚ L :=
      { g.toAlgHom.equalizer e.toAlgHom,
        g.toRingEquiv.toRingHom.eqLocusField e.toRingEquiv.toRingHom with }
    have stable (x : L) (d : ℕ) (eq : x ^ 2 = d) : x ∈ M := by
      change f (f x) = x
      have h : (f x) ^ 2 = x ^ 2 := by rw [← map_pow, eq, map_natCast]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
      · rw [h, h]
      · rw [h, map_neg, h, neg_neg]
    have le : L ≤ M.map L.val :=
      sup_le (adjoin_simple_le_iff.mpr ⟨⟨u, hu⟩, stable _ 13 (Subtype.ext us), rfl⟩)
        (adjoin_simple_le_iff.mpr ⟨⟨v, hv⟩, stable _ 17 (Subtype.ext vs), rfl⟩)
    ext x; obtain ⟨y, hy, he⟩ := le x.prop; have eq : y = x := Subtype.ext he; subst y
    exact congrArg Subtype.val (show g x = e x from hy)
  refine ⟨card, ?_⟩; have dv := Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr pow2
  rcases Nat.prime_two.eq_one_or_self_of_dvd _ dv with h | h
  · have sub := Monoid.exp_eq_one_iff.mp h
    have one : Nat.card (L ≃ₐ[ℚ] L) = 1 := Nat.card_eq_one_iff_unique.mpr ⟨sub, ⟨1⟩⟩
    change Nat.card (L ≃ₐ[ℚ] L) = 4 at card; omega
  · exact h

private lemma allRoots {K : Type*} [Field K] [CharZero K] {u v : K} (us : u ^ 2 = 13)
    (vs : v ^ 2 = 17) (x : K) :
    F x = 0 ↔ x = u ∨ x = -u ∨ x = v ∨ x = -v ∨ x = u * v ∨ x = -(u * v) := by
  have uv : (u * v) ^ 2 = 221 := by rw [mul_pow, us, vs]; norm_num
  simp only [F, mul_eq_zero, sub_eq_zero, ← us, ← vs, ← uv, sq_eq_sq_iff_eq_or_eq_neg]
  tauto

open Classical in
private noncomputable def countAt (p j : ℕ) : ℕ :=
  if p = 2 then min (2 ^ j) 64
  else
    if p = 13 ∨ p = 17 then (if j = 0 then 3 else if j = 1 then p + 2 else 2)
    else if IsSquare (13 : ZMod p) ∧ IsSquare (17 : ZMod p) then 6 else 2

open Classical in
private lemma localCounts
    (sqodd :
      ∀ p : ℕ,
        p.Prime →
          p ≠ 2 →
            ∀ k d : ℕ,
              ¬p ∣ d →
                Nat.card (Rts (p ^ (k + 1)) d) = if IsSquare (d : ZMod p) then 2 else 0)
    (sqeven : ∀ k d : ℕ, 3 ≤ k → d % 8 = 1 → Nat.card (Rts (2 ^ k) d) = 4) (p k : ℕ)
    (hp : p.Prime) : cnt (p ^ (k + 1)) = countAt p k := by
  by_cases two : p = 2
  · subst p; simpa [countAt] using dyadic k (fun j h => sqeven j 17 h rfl)
  by_cases th : p = 13
  · subst p; have sq : IsSquare (17 : ZMod 13) := ⟨2, by decide⟩
    have l (j : ℕ) : Nat.card (Rts (13 ^ (j + 3)) 17) = 2 := by
      simpa [sq] using sqodd 13 (by decide) (by decide) (j + 2) 17 (by decide)
    simpa [countAt] using ram 13 17 k (Or.inl ⟨rfl, rfl⟩) l
  by_cases sv : p = 17
  · subst p; have sq : IsSquare (13 : ZMod 17) := ⟨8, by decide⟩
    have l (j : ℕ) : Nat.card (Rts (17 ^ (j + 3)) 13) = 2 := by
      simpa [sq] using sqodd 17 (by decide) (by decide) (j + 2) 13 (by decide)
    simpa [countAt] using ram 17 13 k (Or.inr ⟨rfl, rfl⟩) l
  simpa [countAt, two, th, sv] using goodCount p k hp ⟨two, th, sv⟩ (sqodd p hp two k)

private lemma allPositive (prime : ∀ p k : ℕ, p.Prime → cnt (p ^ (k + 1)) = countAt p k)
    (n : ℕ) : 0 < n → 0 < cnt n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    intro _; rw [prime p j hp]; unfold countAt; split_ifs <;> positivity
  | zero => omega
  | one => intro _; rw [cnt, Nat.card_eq_fintype_card, Fintype.card_subtype]; decide
  | coprime a b ha hb cop ia ib =>
    intro _; rw [crt cop]
    exact Nat.mul_pos (ia (by omega)) (ib (by omega))

open Classical in
/-- **The exact root counts of an intersective sextic.** The product of the three
quadratics $X^2-13$, $X^2-17$ and $X^2-221$ has no rational root. Its splitting field
is the biquadratic field generated by the square roots of thirteen and seventeen, with
Klein-four Galois group. Yet the product has a root modulo every positive integer.

For the count use the standard square-root lifting formulas as inputs: at an odd prime,
a unit has two square roots at each positive level if its reduction is a square and
none otherwise; modulo $2^k$ for $k\ge3$, an integer congruent to one modulo eight
has four square roots. The Chinese remainder theorem multiplies the counts at coprime
moduli. At an odd prime other than thirteen and seventeen the count is six when both
thirteen and seventeen are squares, and two otherwise. At either exceptional odd
prime $p$ the counts at levels one, two and all higher levels are $3,p+2,2$.
Modulo $2^k$ for $k\ge1$ the count is the smaller of $2^{k-1}$ and sixty-four.
These formulas count residue classes, including ones where the product vanishes
without any one factor vanishing at the full precision.

Source: J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf),
version 5.10, Exercise 1-8, p. 26, with the reference on p. 132. The exercise asks
for local existence and global nonexistence; the exact counts are deductions. -/
public theorem intersective_sextic_exact_prime_power_root_counts :
    let f {R : Type} [CommRing R] (x : R) := (x ^ 2 - 13) * (x ^ 2 - 17) * (x ^ 2 - 221)
    let N (n : ℕ) := Nat.card { x : ZMod n // f x = 0 }
    (∀ x : ℚ, f x ≠ 0) ∧
      (∀ (K : Type) [Field K] [CharZero K] (u v : K),
          u ^ 2 = 13 →
            v ^ 2 = 17 →
              let L := ℚ⟮u⟯ ⊔ ℚ⟮v⟯
              Module.finrank ℚ L = 4 ∧
                IsGalois ℚ L ∧
                  IsKleinFour (L ≃ₐ[ℚ] L) ∧
                    (∀ x : K,
                        f x = 0 ↔
                          x = u ∨ x = -u ∨ x = v ∨ x = -v ∨ x = u * v ∨ x = -(u * v)) ∧
                      (∀ M : IntermediateField ℚ K, L ≤ M ↔ ∀ x : K, f x = 0 → x ∈ M)) ∧
        (∀ a b : ℕ, a.Coprime b → N (a * b) = N a * N b) ∧
          ((∀ p : ℕ,
              p.Prime →
                p ≠ 2 →
                  ∀ k d : ℕ,
                    ¬p ∣ d →
                      Nat.card { x : ZMod (p ^ (k + 1)) // x ^ 2 = d } =
                        if IsSquare (d : ZMod p) then 2 else 0) →
            (∀ k d : ℕ,
                3 ≤ k → d % 8 = 1 → Nat.card { x : ZMod (2 ^ k) // x ^ 2 = d } = 4) →
              (∀ p k : ℕ,
                  p.Prime →
                    N (p ^ (k + 1)) =
                      if p = 2 then min (2 ^ k) 64
                      else
                        if p = 13 ∨ p = 17 then
                          (if k = 0 then 3 else if k = 1 then p + 2 else 2)
                        else
                          if IsSquare (13 : ZMod p) ∧ IsSquare (17 : ZMod p) then 6
                          else 2) ∧
                (∀ n : ℕ, 0 < n → ∃ x : ZMod n, f x = 0)) := by
  intro f N; refine ⟨?_, ?_, fun _ _ h => crt h, ?_⟩
  · intro x h; change F x = 0 at h; simp only [F, mul_eq_zero, sub_eq_zero] at h
    rcases h with (h | h) | h
    · exact notSqRat (n := 13) (by decide +kernel) ⟨x, by simpa [sq] using h.symm⟩
    · exact notSqRat (n := 17) (by decide +kernel) ⟨x, by simpa [sq] using h.symm⟩
    · exact notSqRat (n := 221) (by decide +kernel) ⟨x, by simpa [sq] using h.symm⟩
  · intro K _ _ u v us vs L; obtain ⟨deg, gal, _⟩ := fieldData us vs
    have roots := allRoots us vs; refine ⟨deg, gal, klein us vs, roots, ?_⟩; intro M
    constructor
    · intro le x zero
      have hu : u ∈ M :=
        le ((show ℚ⟮u⟯ ≤ L from le_sup_left) (mem_adjoin_simple_self ℚ u))
      have hv : v ∈ M :=
        le ((show ℚ⟮v⟯ ≤ L from le_sup_right) (mem_adjoin_simple_self ℚ v))
      rcases (roots x).mp zero with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hu
      · exact M.neg_mem hu
      · exact hv
      · exact M.neg_mem hv
      · exact M.mul_mem hu hv
      · exact M.neg_mem (M.mul_mem hu hv)
    · intro h
      exact
        sup_le (adjoin_simple_le_iff.mpr (h _ ((roots u).mpr (by tauto))))
          (adjoin_simple_le_iff.mpr (h _ ((roots v).mpr (by tauto))))
  · intro ho he; have loc := localCounts ho he; refine ⟨loc, ?_⟩; intro n hn
    obtain ⟨⟨x, h⟩⟩ := Nat.card_pos_iff.mp (allPositive loc n hn) |>.1; exact ⟨x, h⟩


end ZMod
