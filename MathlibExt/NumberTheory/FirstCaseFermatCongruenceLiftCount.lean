/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-!
# Unit solutions to the Fermat congruence at powers of the exponent

## References

* J. S. Milne, *Algebraic Number Theory*, Chapter 6.
-/

namespace ZMod
open Finset
private abbrev U (m : ℕ) :=
  (ZMod m)ˣ

private abbrev powers (p m : ℕ) :=
  (powMonoidHom p : U m →* U m).range

private abbrev good (p : ℕ) (a : ZMod p) :=
  a ≠ 0 ∧ a ≠ 1 ∧ ((a.val : ZMod (p ^ 2)) ^ p + (1 - (a.val : ZMod (p ^ 2))) ^ p = 1)

private abbrev sol (p m : ℕ) :=
  { t : U m × U m // t.1.val ^ p + t.2.val ^ p = 1 }

private abbrev triple (p m : ℕ) :=
  { t : U m × U m × U m // t.1.val ^ p + t.2.1.val ^ p = t.2.2.val ^ p }

private lemma cardProj {A B : Type*} [Finite A] [Finite B] (f : A → B) (k : ℕ)
    (count : ∀ b, Nat.card { a // f a = b } = k) : Nat.card A = Nat.card B * k := by
  classical let _fermatCongruenceFiberFintype : Fintype B := Fintype.ofFinite _
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv f).symm, Nat.card_sigma]
  simp [count, Nat.card_eq_fintype_card]

variable {p : ℕ} [Fact p.Prime]

private abbrev hp : p.Prime :=
  Fact.out

private noncomputable abbrev red₁ (k : ℕ) :=
  ZMod.castHom (dvd_pow_self p (by omega : k + 2 ≠ 0)) (ZMod p)

private noncomputable abbrev red₂ (k : ℕ) :=
  ZMod.castHom (pow_dvd_pow p (by omega : 2 ≤ k + 2)) (ZMod (p ^ 2))

private noncomputable abbrev uRed (k : ℕ) :=
  ZMod.unitsMap (dvd_pow_self p (by omega : k + 2 ≠ 0))

private noncomputable abbrev vRed (k : ℕ) :=
  ZMod.unitsMap (pow_dvd_pow p (by omega : 2 ≤ k + 2))

private lemma ucard (k : ℕ) : Nat.card (U (p ^ (k + 2))) = p ^ (k + 1) * (p - 1) := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hp]

private lemma uker (k : ℕ) : Nat.card (uRed (p := p) k).ker = p ^ (k + 1) := by
  have eq :=
    Subgroup.card_ker_mul_card_of_surjective
      (ZMod.unitsMap_surjective (dvd_pow_self p (by omega : k + 2 ≠ 0)))
  rw [ucard,
    show Nat.card (U p) = p - 1 by
  rw [Nat.card_eq_fintype_card, ZMod.card_units]] at eq
  exact Nat.eq_of_mul_eq_mul_right (by have := (hp (p := p)).two_le; omega) eq

private lemma powData (odd : p ≠ 2) (k : ℕ) :
    (powers p (p ^ (k + 2))).index = p ∧
      Nat.card (powMonoidHom p : U (p ^ (k + 2)) →* _).ker = p := by
  let _fermatPrimePowerCyclic := ZMod.isCyclic_units_of_prime_pow p hp odd (k + 2)
  rw [IsCyclic.index_powMonoidHom_range, IsCyclic.card_powMonoidHom_ker, ucard,
    Nat.gcd_eq_right (dvd_mul_of_dvd_left (dvd_pow_self p (by omega : k + 1 ≠ 0)) _)]
  exact ⟨rfl, rfl⟩

private lemma detect (odd : p ≠ 2) (k : ℕ) :
    powers p (p ^ (k + 2)) = (powers p (p ^ 2)).comap (vRed k) := by
  let H := powers p (p ^ (k + 2)); let J := (powers p (p ^ 2)).comap (vRed k)
  have le : H ≤ J := by rintro x ⟨y, rfl⟩; exact ⟨vRed k y, (map_pow (vRed k) y p).symm⟩
  have i : J.index = p :=
    ((powers p (p ^ 2)).index_comap_of_surjective (ZMod.unitsMap_surjective _)).trans
      (powData odd 0).1
  have eq := Subgroup.relIndex_mul_index le; rw [i, (powData odd k).1] at eq
  exact
    le_antisymm le
      (Subgroup.relIndex_eq_one.mp
        (Nat.eq_of_mul_eq_mul_right hp.pos (eq.trans (one_mul p).symm)))

private lemma samePower (x y : U (p ^ 2)) (e : uRed 0 x = uRed 0 y) : x ^ p = y ^ p := by
  let b : (uRed (p := p) 0).ker := ⟨x / y, by rw [MonoidHom.mem_ker, map_div, e]; simp⟩
  have h : b ^ Nat.card (uRed (p := p) 0).ker = 1 := pow_card_eq_one'; rw [uker] at h
  have g := congrArg Subtype.val h; change (x / y) ^ (p ^ 1) = 1 at g
  rw [pow_one, div_pow] at g; exact div_eq_one.mp g

private lemma reflectUnit (k : ℕ) (x : ZMod (p ^ (k + 2))) : IsUnit x ↔ red₁ k x ≠ 0 := by
  have h : x = (x.val : ZMod (p ^ (k + 2))) := (ZMod.natCast_zmod_val x).symm
  have eq : red₁ k x = (x.val : ZMod p) := by conv_lhs => rw [h, map_natCast]
  rw [eq]
  conv_lhs => rw [h, ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega)]
  rw [← isUnit_iff_ne_zero, ZMod.isUnit_iff_coprime]

private lemma projection₂ (k : ℕ) (x : ZMod (p ^ (k + 2))) :
    red₁ 0 (red₂ k x) = red₁ k x := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast, map_natCast]

private lemma twoPower (k : ℕ) (x : U (p ^ (k + 2))) (a : ZMod (p ^ 2))
    (h : red₁ 0 a = red₁ k x.val) : red₂ k (x.val ^ p) = a ^ p := by
  have ha := (reflectUnit 0 a).mpr (h ▸ (reflectUnit k x.val).mp x.isUnit)
  have eq : uRed 0 (vRed k x) = uRed 0 ha.unit := by
    apply Units.ext
    exact (projection₂ k x.val).trans h.symm
  have zz := congrArg Units.val (samePower _ _ eq); rw [map_pow]; exact zz

private lemma admissible (odd : p ≠ 2) (k : ℕ) (x : U (p ^ (k + 2))) :
    (∃ y : U (p ^ (k + 2)), x.val ^ p + y.val ^ p = 1) ↔ good p (red₁ k x.val) := by
  let a := red₁ k x.val; let a₂ : ZMod (p ^ 2) := a.val
  have aR : red₁ 0 a₂ = a := by
    change red₁ 0 (a.val : ZMod (p ^ 2)) = a
    rw [map_natCast, ZMod.natCast_zmod_val]
  have x₀ : a ≠ 0 := (reflectUnit k x.val).mp x.isUnit
  have hx := twoPower k x a₂ aR
  constructor
  · rintro ⟨y, sum⟩; have r := congrArg (red₁ k) sum
    rw [map_add, map_pow, map_pow, map_one, ZMod.pow_card, ZMod.pow_card] at r
    have hy : red₁ k y.val = 1 - a := eq_sub_of_add_eq' r
    have h₂ := twoPower k y (1 - a₂) (by rw [map_sub, map_one, aR, hy])
    have y₀ := (reflectUnit k y.val).mp y.isUnit
    refine ⟨x₀, fun ha => y₀ (by rw [hy, show a = 1 from ha, sub_self]), ?_⟩
    have eq := congrArg (red₂ k) sum; rwa [map_add, map_one, hx, h₂] at eq
  · rintro ⟨_, an, eq⟩; let t := 1 - x.val ^ p
    have tn : IsUnit t := by
      apply (reflectUnit k t).mpr
      change red₁ k (1 - x.val ^ p) ≠ 0; rw [map_sub, map_one, map_pow, ZMod.pow_card]
      exact sub_ne_zero.mpr (Ne.symm an)
    have b : IsUnit (1 - a₂) :=
      (reflectUnit 0 _).mpr
        (by rw [map_sub, map_one, aR]; exact sub_ne_zero.mpr (Ne.symm an))
    have mem : tn.unit ∈ powers p (p ^ (k + 2)) := by
      rw [detect odd]
      refine ⟨b.unit, ?_⟩; apply Units.ext; change (1 - a₂) ^ p = red₂ k (1 - x.val ^ p)
      rw [map_sub, map_one, hx]; exact eq_sub_of_add_eq' eq
    obtain ⟨y, hy⟩ := mem; refine ⟨y, ?_⟩; have yy := congrArg Units.val hy
    change y.val ^ p = 1 - x.val ^ p at yy; rw [yy, add_sub_cancel]

private lemma normalized (odd : p ≠ 2) (k : ℕ) :
    Nat.card (sol p (p ^ (k + 2))) = Nat.card { a : ZMod p // good p a } * p ^ (k + 2) := by
  classical
  let A := { a : ZMod p // good p a }
  let X := { x : U (p ^ (k + 2)) // good p (red₁ k x.val) }
  let f (x : X) : A := ⟨_, x.property⟩
  have cardX : Nat.card X = Nat.card A * p ^ (k + 1) := by
    apply cardProj f; intro a; let v := Units.mk0 a.val a.property.1
    let e : { x : X // f x = a } ≃ ((uRed k) ⁻¹' { v }) :=
      { toFun := fun x => ⟨x.val.val, Units.ext (congrArg Subtype.val x.property)⟩
        invFun := fun y =>
          ⟨⟨y.val, by
              have h : red₁ k y.val.val = a.val :=
                congrArg Units.val (show uRed k y.val = v from y.property)
              rw [h]; exact a.property⟩,
            Subtype.ext (congrArg Units.val (show uRed k y.val = v from y.property))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact
      (Nat.card_congr
            (e.trans
              (MonoidHom.fiberEquivKerOfSurjective (ZMod.unitsMap_surjective _) v))).trans
        (uker k)
  let g (t : sol p (p ^ (k + 2))) : X :=
    ⟨t.val.1, (admissible odd k t.val.1).mp ⟨t.val.2, t.property⟩⟩
  have cardS : Nat.card (sol p (p ^ (k + 2))) = Nat.card X * p := by
    apply cardProj g; intro x; obtain ⟨y, sum⟩ := (admissible odd k x.val).mpr x.property
    let P := (powMonoidHom p : U (p ^ (k + 2)) →* _)
    let e : { t : sol p (p ^ (k + 2)) // g t = x } ≃ (P ⁻¹' {P y}) :=
      { toFun := fun t =>
          ⟨t.val.val.2, by
            apply Units.ext; change t.val.val.2.val ^ p = y.val ^ p
            have eq := t.val.property
            rw [show t.val.val.1 = x.val from congrArg Subtype.val t.property] at eq
            exact add_left_cancel (eq.trans sum.symm)⟩
        invFun := fun v =>
          ⟨⟨(x.val, v.val), by
              change x.val.val ^ p + v.val.val ^ p = 1
              rw [show v.val.val ^ p = y.val ^ p from
                  congrArg Units.val (show P v.val = P y from v.property)]
              exact sum⟩,
            rfl⟩
        left_inv := by
          intro t; apply Subtype.ext; apply Subtype.ext
          exact Prod.ext (congrArg Subtype.val t.property).symm rfl
        right_inv := fun _ => rfl }
    exact (Nat.card_congr (e.trans (P.fiberEquivKer y))).trans (powData odd k).2
  rw [cardS, cardX, mul_assoc, ← pow_succ]

private noncomputable def scale (m : ℕ) : triple p m ≃ sol p m × U m := by
  refine
    { toFun := fun ⟨⟨x, y, z⟩, h⟩ => (⟨(x / z, y / z), ?_⟩, z),
      invFun := fun ⟨⟨⟨x, y⟩, h⟩, z⟩ => ⟨(x * z, y * z, z), ?_⟩, left_inv := ?_,
      right_inv := ?_ }
  · change (x.val) ^ p + y.val ^ p = z.val ^ p at h
    change (↑x * ((↑z⁻¹) : ZMod m)) ^ p + (↑y * ((↑z⁻¹) : ZMod m)) ^ p = 1
    rw [mul_pow, mul_pow, ← add_mul, h, ← mul_pow,
      show z.val * ((↑z⁻¹) : ZMod m) = 1 from z.val_inv, one_pow]
  · change x.val ^ p + y.val ^ p = 1 at h
    change (x.val * z.val) ^ p + (y.val * z.val) ^ p = z.val ^ p
    rw [mul_pow, mul_pow, ← add_mul, h, one_mul]
  · rintro ⟨⟨x, y, z⟩, h⟩; apply Subtype.ext; simp
  · rintro ⟨⟨⟨x, y⟩, h⟩, z⟩; apply Prod.ext
    · apply Subtype.ext; simp
    · rfl

private lemma small (q : ℕ) [Fact q.Prime] :
    Nat.card { a : ZMod q // good q a } =
      (Finset.univ.filter
          (fun a : Fin q =>
            1 < a.val ∧
              ((a.val : ZMod (q ^ 2)) ^ q + (1 - (a.val : ZMod (q ^ 2))) ^ q =
                1))).card := by
  classical
  let e : ZMod q ≃ Fin q :=
    { toFun := fun x => ⟨x.val, ZMod.val_lt _⟩, invFun := fun i => (i.val : ZMod q),
      left_inv := ZMod.natCast_zmod_val,
      right_inv := fun i =>
        Fin.ext
          (by
            change ((i.val : ZMod q)).val = i.val
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]) }
  have eq (x : ZMod q) : (e x).val = x.val := rfl
  let pred (a : Fin q) :=
    1 < a.val ∧ ((a.val : ZMod (q ^ 2)) ^ q + (1 - (a.val : ZMod (q ^ 2))) ^ q = 1)
  have ev (x : ZMod q) : good q x ↔ pred (e x) := by
    unfold good pred; rw [eq]; have zero : x = 0 ↔ x.val = 0 := by simp
    have one : x = 1 ↔ x.val = 1 := by rw [← (ZMod.val_injective q).eq_iff, ZMod.val_one]
    simp only [ne_eq, zero, one]; constructor
    · rintro ⟨a, b, c⟩; exact ⟨by omega, c⟩
    · rintro ⟨a, b⟩; exact ⟨by omega, by omega, b⟩
  rw [Nat.card_congr (Equiv.subtypeEquiv e ev), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- **Lifting unit solutions of the first-case Fermat congruence.**
Let the exponent be an odd prime. Let $A_p$ count the residues $a$ with $1<a<p$ such that
$a^p+(1-a)^p\equiv1\pmod{p^2}$. At every level from the square onwards, the number of ordered unit
pairs summing to one after taking prime powers is $A_p\,p^n$. Allowing a third unit on the right
multiplies it by $\varphi(p^n)$. Being a prime power in the unit group is detected modulo the prime
squared; every such value has exactly as many roots as the prime. $A_3=A_5=0$ and $A_7=2$.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, proof of Theorem 6.8, p. 102. The proof eliminates three and five by congruences
modulo nine and twenty-five. The counts at all higher powers, including the positive count
at seven, are derived here; these are local congruences, not assertions of integer solutions.
-/
public theorem first_case_fermat_unit_congruences_at_all_levels (odd : p ≠ 2) (n : ℕ)
    (hn : 2 ≤ n) :
    let A (q : ℕ) :=
      (Finset.univ.filter
          (fun a : Fin q =>
            1 < a.val ∧
              ((a.val : ZMod (q ^ 2)) ^ q + (1 - (a.val : ZMod (q ^ 2))) ^ q = 1))).card
    let U := (ZMod (p ^ n))ˣ
    (∀ x : U,
        (∃ y : U, y ^ p = x) ↔
          ∃ y : (ZMod (p ^ 2))ˣ, y ^ p = ZMod.unitsMap (pow_dvd_pow p hn) x) ∧
      (∀ x : U, Nat.card { y : U // y ^ p = x ^ p } = p) ∧
        Nat.card { t : U × U // t.1.val ^ p + t.2.val ^ p = 1 } = A p * p ^ n ∧
          Nat.card { t : U × U × U // t.1.val ^ p + t.2.1.val ^ p = t.2.2.val ^ p } =
              (p ^ n).totient * (A p * p ^ n) ∧
            A 3 = 0 ∧ A 5 = 0 ∧ A 7 = 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; intro A U
  have eq := (normalized (p := p) odd k).trans (congrArg (· * p ^ (k + 2)) (small p))
  refine ⟨?_, ?_, eq, ?_, by decide +kernel⟩
  · intro x; exact SetLike.ext_iff.mp (detect odd k) x
  · intro x
    exact
      (Nat.card_congr ((powMonoidHom p : U →* U).fiberEquivKer x)).trans (powData odd k).2
  · rw [Nat.card_congr (scale (p := p) (p ^ (k + 2))), Nat.card_prod, eq, ucard,
      Nat.totient_prime_pow_succ hp, mul_comm]


end ZMod
