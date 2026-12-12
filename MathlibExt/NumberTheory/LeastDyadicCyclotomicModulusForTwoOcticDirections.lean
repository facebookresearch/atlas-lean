/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic

/-!
# Least dyadic cyclotomic modulus for two octic directions
-/

namespace LocalCyclotomic
open scoped NumberField
private abbrev T :=
  ZMod 2 × ZMod 8 × ZMod 8

private abbrev V :=
  ZMod 2 × ZMod 2

private def parity : T →+ V :=
  ((ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)).toAddMonoidHom.prodMap
        (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)).toAddMonoidHom).comp
    (AddMonoidHom.snd _ _)

private lemma ptest :
    Function.Surjective parity ∧
      (∀ x : T, (4 : ℕ) • x = 0 → parity x = 0) ∧ ∀ x : T, (8 : ℕ) • x = 0 :=
  by decide +kernel

private lemma nogood (m : ℕ) (x : T) (h : m • x = 0) (n : ¬8 ∣ m) : parity x = 0 := by
  have dv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
  have order := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (ptest.2.2 x)
  have ne : addOrderOf x ≠ 8 := fun eq => n (eq ▸ dv)
  have aux (k : ℕ) (d : k ∣ 8) (z : k ≠ 8) : k ∣ 4 := by
    have lim := Nat.le_of_dvd (by decide : 0 < 8) d; interval_cases k <;> norm_num at *
  exact ptest.2.1 _ (addOrderOf_dvd_iff_nsmul_eq_zero.mp (aux _ order ne))

private lemma needsBoth (m n : ℕ) [NeZero m] [NeZero n]
    (f : (ZMod 2 × ZMod m × ZMod n) →+ T) (onto : Function.Surjective f) :
    8 ∣ m ∧ 8 ∣ n := by
  let g := parity.comp f; have gs : Function.Surjective g := ptest.1.comp onto
  have tors {k : ℕ} (i : ZMod k →+ (ZMod 2 × ZMod m × ZMod n)) (z : ZMod k) :
    k • f (i z) = 0 := by
    rw [← map_nsmul, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero,
      map_zero]
  let e₀ : ZMod 2 →+ (ZMod 2 × ZMod m × ZMod n) := AddMonoidHom.inl _ _
  let e₁ : ZMod m →+ (ZMod 2 × ZMod m × ZMod n) :=
    (AddMonoidHom.inr _ _).comp (AddMonoidHom.inl _ _)
  let e₂ : ZMod n →+ (ZMod 2 × ZMod m × ZMod n) :=
    (AddMonoidHom.inr _ _).comp (AddMonoidHom.inr _ _)
  have z₀ (x) : g (e₀ x) = 0 := nogood _ _ (tors e₀ x) (by decide)
  have rep (x : ZMod 2 × ZMod m × ZMod n) : g x = g (e₁ x.2.1) + g (e₂ x.2.2) := by
    have eq : x = e₀ x.1 + e₁ x.2.1 + e₂ x.2.2 := by
      rcases x with ⟨a, b, c⟩
      simp [e₀, e₁, e₂]
    conv_lhs => rw [eq, map_add, map_add, z₀, zero_add]
  have no {k : ℕ} [NeZero k] (h : ZMod k →+ V) : ¬Function.Surjective h := by
    intro s
    have vals (x : ZMod k) : h x = 0 ∨ h x = h 1 := by
      have ex : h x = x.val • h 1 := by
        rw [← map_nsmul, Nat.smul_one_eq_cast, ZMod.natCast_zmod_val]
      rw [ex]; have d : 2 • h 1 = 0 := (by decide : ∀ v : V, (2 : ℕ) • v = 0) _
      rcases Nat.mod_two_eq_zero_or_one x.val with v | v
      · left; rw [show x.val = 2 * (x.val / 2) by omega, mul_nsmul, d, nsmul_zero]
      · right
        rw [show x.val = 2 * (x.val / 2) + 1 by omega, add_nsmul, mul_nsmul, d,
          nsmul_zero, one_nsmul, zero_add]
    obtain ⟨y, a, b⟩ := (by decide : ∀ v : V, ∃ y : V, y ≠ 0 ∧ y ≠ v) (h 1)
    obtain ⟨x, rfl⟩ := s y; exact (vals x).elim a b
  constructor
  · by_contra z; apply no (g.comp e₂); intro v; obtain ⟨x, rfl⟩ := gs v
    exact
      ⟨x.2.2, by
        rw [rep, show g (e₁ x.2.1) = 0 from nogood m _ (tors e₁ x.2.1) z, zero_add]; rfl⟩
  · by_contra z; apply no (g.comp e₁); intro v; obtain ⟨x, rfl⟩ := gs v
    exact
      ⟨x.2.1, by
        rw [rep, show g (e₂ x.2.2) = 0 from nogood n _ (tors e₂ x.2.2) z, add_zero]; rfl⟩

private lemma smallOdd (b : ℕ) (pos : 0 < b) (odd : Odd b)
    (div : 8 ∣ orderOf (2 : ZMod b)) : 17 ≤ b := by
  by_contra! lim
  have cr :
    ∀ m : Fin 17,
      0 < m.val →
        Odd m.val → ∃ k : Fin 16, 0 < k.val ∧ ¬8 ∣ k.val ∧ (2 : ZMod m.val) ^ k.val = 1 :=
    by decide +kernel
  obtain ⟨k, _, nd, h⟩ := cr ⟨b, lim⟩ pos odd
  exact nd (div.trans (orderOf_dvd_of_pow_eq_one h))

private lemma tOrder : orderOf (2 : ZMod 17) = 8 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide); intro p hp h
  have e : p = 2 :=
    (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from h))
  subst p; decide

private def encode : Multiplicative (ZMod 2 × ZMod 8) →* (ZMod 32)ˣ
    where
  toFun t := (-1) ^ t.toAdd.1.val * (ZMod.unitOfCoprime 5 (by decide)) ^ t.toAdd.2.val
  map_one' := by decide
  map_mul' := by decide +kernel

private lemma realization :
    Nonempty
      (((ZMod 32)ˣ × Multiplicative (ZMod (orderOf (2 : ZMod 17)))) ≃*
        Multiplicative T) := by
  rw [tOrder]; let e := MulEquiv.ofBijective encode (by constructor <;> decide +kernel)
  let f : ((ZMod 32)ˣ × Multiplicative (ZMod 8)) →* Multiplicative T :=
    {
      toFun := fun x =>
        let a := (e.symm x.1).toAdd
        Multiplicative.ofAdd (a.1, a.2, x.2.toAdd),
      map_one' := by
        change ((e.symm 1).toAdd.1, (e.symm 1).toAdd.2, (0 : ZMod 8)) = (0, 0, 0)
        rw [map_one]; rfl,
      map_mul' := by
        rintro ⟨a, b⟩ ⟨c, d⟩
        change ((e.symm (a * c)).toAdd.1, (e.symm (a * c)).toAdd.2, (b * d).toAdd) = _
        rw [map_mul]; rfl }
  have sur : Function.Surjective f := by
    intro x; let y := Multiplicative.ofAdd (x.toAdd.1, x.toAdd.2.1)
    refine ⟨(e y, Multiplicative.ofAdd x.toAdd.2.2), ?_⟩
    change
      Multiplicative.ofAdd ((e.symm (e y)).toAdd.1, (e.symm (e y)).toAdd.2, x.toAdd.2.2) =
        x
    rw [e.symm_apply_apply]; rfl
  have eq :
    Nat.card ((ZMod 32)ˣ × Multiplicative (ZMod 8)) = Nat.card (Multiplicative T) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide +kernel
  exact ⟨MulEquiv.ofBijective f (sur.bijective_of_nat_card_le eq.le)⟩

private noncomputable def powerMap {U : Type*} [CommGroup U] (n : ℕ) (x : U)
    (z : x ^ n = 1) : ZMod n →+ Additive U :=
  ZMod.lift n
    ⟨zmultiplesHom (Additive U) (Additive.ofMul x), by
      change (n : ℤ) • Additive.ofMul x = 0; rw [natCast_zsmul]; exact z⟩

private lemma powerMapInt {U : Type*} [CommGroup U] (n : ℕ) (x : U) (h : x ^ n = 1)
    (i : ℤ) : powerMap n x h (i : ZMod n) = Additive.ofMul (x ^ i) :=
  ZMod.lift_coe (n := n) (f :=
    ⟨zmultiplesHom (Additive U) (Additive.ofMul x), by
      change (n : ℤ) • Additive.ofMul x = 0; rw [natCast_zsmul]; exact h⟩)
    i

private lemma cover (a n : ℕ) :
    ∃ f :
      (ZMod 2 × ZMod (2 ^ (a - 2)) × ZMod n) →+
        Additive ((ZMod (2 ^ a))ˣ × Multiplicative (ZMod n)),
      Function.Surjective f := by
  let U := (ZMod (2 ^ a))ˣ; let m := 2 ^ (a - 2); let g : U := ZMod.unitFive
  have h : g ^ m = 1 := by
    change g ^ (2 ^ (a - 2)) = 1; rw [← ZMod.orderOf_unitFive a]
    exact pow_orderOf_eq_one _
  let A := powerMap 2 (-1 : U) (by simp); let B := powerMap m g h
  let f : (ZMod 2 × ZMod m × ZMod n) →+ Additive (U × Multiplicative (ZMod n)) :=
    {
      toFun := fun x =>
        Additive.ofMul ((A x.1).toMul * (B x.2.1).toMul, Multiplicative.ofAdd x.2.2),
      map_zero' := by
        change ((A 0).toMul * (B 0).toMul, Multiplicative.ofAdd (0 : ZMod n)) = 1
        rw [A.map_zero, B.map_zero]; exact Prod.ext (one_mul _) rfl,
      map_add' := by
        intro x y; apply Prod.ext
        · change (A (x.1 + y.1)).toMul * (B (x.2.1 + y.2.1)).toMul = _
          rw [A.map_add, B.map_add]
          change
            ((A x.1).toMul * (A y.1).toMul) * ((B x.2.1).toMul * (B y.2.1).toMul) =
              ((A x.1).toMul * (B x.2.1).toMul) * ((A y.1).toMul * (B y.2.1).toMul)
          ac_rfl
        · rfl }
  refine ⟨f, ?_⟩; rintro ⟨u, t⟩
  obtain ⟨⟨⟨v, iv⟩, ⟨w, iw⟩⟩, eq⟩ := (ZMod.isComplement'_zpowers_unitFive_neg_one a).2 u
  obtain ⟨i, ri⟩ := iv; obtain ⟨j, rj⟩ := iw
  refine ⟨((j : ZMod 2), (i : ZMod m), t.toAdd), ?_⟩; apply Prod.ext
  · change (A (j : ZMod 2)).toMul * (B (i : ZMod m)).toMul = u
    rw [show A (j : ZMod 2) = _ from powerMapInt ..,
      show B (i : ZMod m) = _ from powerMapInt ..]
    change (-1 : U) ^ j * g ^ i = u; change (-1 : U) ^ j = w at rj
    change g ^ i = v at ri; rw [rj, ri, mul_comm]; exact eq
  · rfl

private abbrev GroupAt (a b : ℕ) :=
  (ZMod (2 ^ a))ˣ × Multiplicative (ZMod (orderOf (2 : ZMod b)))

private lemma lower (a b : ℕ) (hb : 0 < b) (odd : Odd b)
    (f : GroupAt a b →* Multiplicative T) (sur : Function.Surjective f) :
    5 ≤ a ∧ 17 ≤ b ∧ 544 ≤ 2 ^ a * b := by
  let _octicOddNonzero : NeZero b := ⟨hb.ne'⟩
  have c : Nat.Coprime 2 b :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨k, h⟩ := odd; omega)
  have nz : 0 < orderOf (2 : ZMod b) := by
    let u := ZMod.unitOfCoprime 2 c
    change 0 < orderOf (u : ZMod b); rw [orderOf_units]; exact orderOf_pos _
  let _octicOrderNonzero : NeZero (orderOf (2 : ZMod b)) := ⟨nz.ne'⟩
  obtain ⟨g, onto⟩ := cover a (orderOf (2 : ZMod b)); let h := f.toAdditive.comp g
  obtain ⟨u, v⟩ := needsBoth _ _ h (sur.comp onto)
  have five : 5 ≤ a := by by_contra! z; interval_cases a <;> norm_num at u
  have bt := smallOdd b hb odd v
  have p : 32 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) five
  exact ⟨five, bt, Nat.mul_le_mul p bt⟩

private lemma ramification {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension { 544 } ℚ K] (P : Ideal (𝓞 K)) [P.IsMaximal]
    [P.LiesOver (Ideal.span {(2 : ℤ)})] : P.ramificationIdx ℤ = 16 ∧ P.inertiaDeg ℤ = 8 := by
  have r :=
    IsCyclotomicExtension.Rat.ramificationIdx_eq 544 K P
      (by decide : 544 = 2 ^ (4 + 1) * 17) (by decide : ¬2 ∣ 17)
  have f :=
    IsCyclotomicExtension.Rat.inertiaDeg_eq 544 K P (by decide : 544 = 2 ^ (4 + 1) * 17)
      (by decide : ¬2 ∣ 17)
  exact ⟨r, f.trans tOrder⟩

/-- **The least dyadic cyclotomic modulus with two independent octic directions.**
Over the dyadic rationals, the smallest positive root-of-unity modulus admitting
an abelian subextension with group $C_2\times C_8\times C_8$ is 544. Use the
local cyclotomic decomposition: the Galois group for modulus $2^a b$, with $b$
odd, is the product of the unit group modulo $2^a$ and the cyclic unramified
group of order the multiplicative order of two modulo $b$. In its elementary
quotient the two octic factors require two independent directions; a sign cannot
supply one. This forces $a\ge5$ and eight to divide the unramified degree. The
least odd part that works is seventeen. This is a minimum, not a divisibility
condition on all possible moduli.

At 544 the local degree is 128, with ramification index sixteen and residue degree
eight. Using the cyclotomic different formula for the totally ramified part and
unramified base change, the discriminant exponent is 512.

Source: Kiran S. Kedlaya, [*Notes on class field theory*](https://kskedlaya.org/cft/sec_localkronweb.html#exer-2power-extension),
§1.3, Exercise 3 and Lemma 1.3.2. The least modulus and discriminant computation
are refinements of the existence question at exponent eight. -/
public theorem least_dyadic_cyclotomic_modulus_for_two_octic_directions :
    let T := Multiplicative (ZMod 2 × ZMod 8 × ZMod 8)
    let G (a b : ℕ) := (ZMod (2 ^ a))ˣ × Multiplicative (ZMod (orderOf (2 : ZMod b)))
    Nonempty (G 5 17 ≃* T) ∧
      orderOf (2 : ZMod 17) = 8 ∧
        Nat.card T = 128 ∧
          (∀ a b : ℕ,
              0 < b →
                Odd b →
                  ∀ f : G a b →* T,
                    Function.Surjective f → 5 ≤ a ∧ 17 ≤ b ∧ 544 ≤ 2 ^ a * b) ∧
            IsLeast
                {m : ℕ |
                  ∃ a b : ℕ,
                    0 < b ∧
                      Odd b ∧ m = 2 ^ a * b ∧ ∃ f : G a b →* T, Function.Surjective f}
                544 ∧
              ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension { 544 } ℚ K]
                (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver (Ideal.span {(2 : ℤ)})],
                P.ramificationIdx ℤ = 16 ∧
                  P.inertiaDeg ℤ = 8 ∧
                    P.ramificationIdx ℤ * P.inertiaDeg ℤ = 128 ∧
                      P.inertiaDeg ℤ * (5 * P.ramificationIdx ℤ - P.ramificationIdx ℤ) =
                        512 := by
  intro T G
  refine
    ⟨realization, tOrder, by
      change Nat.card (ZMod 2 × ZMod 8 × ZMod 8) = 128
      rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod, Nat.card_zmod], lower, ?_, ?_⟩
  · obtain ⟨e⟩ := realization
    exact
      ⟨⟨5, 17, by decide, by decide, by decide, e.toMonoidHom, e.surjective⟩, by
        rintro n ⟨a, b, hb, odd, rfl, f, s⟩; exact (lower a b hb odd f s).2.2⟩
  · intro K _ _ _ P _ _; obtain ⟨r, s⟩ := ramification P
    exact ⟨r, s, by rw [r, s], by rw [r, s]⟩


end LocalCyclotomic
