/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Tamagawa numbers of ramified quadratic twists of a Mordell curve
-/

namespace WeierstrassCurve
open Polynomial
private abbrev twist (p : ℕ) : WeierstrassCurve ℤ :=
  ⟨0, 0, 0, 0, 2 * (p : ℤ) ^ 3⟩

private noncomputable abbrev localCurve (p : ℕ) [Fact p.Prime] :=
  (twist p).map (Int.castRingHom ℚ_[p])

private lemma disc (p : ℕ) : (twist p).Δ = -1728 * (p : ℤ) ^ 6 := by
  simp [Δ, b₂, b₄, b₆, b₈]; ring

private lemma valDisc (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    (localCurve p).Δ.valuation = 6 := by
  have prime := (Fact.out : p.Prime)
  have ne : ¬p ∣ 1728 := by
    intro dv; have h : p ∣ 2 ^ 6 * 3 ^ 3 := dv
    rcases prime.dvd_mul.mp h with h | h
    · exact
        (by omega : p ≠ 2)
          ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow h))
    · exact
        (by omega : p ≠ 3)
          ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp (prime.dvd_of_dvd_pow h))
  have he : (localCurve p).Δ = ((((-1728 : ℚ) * (p : ℚ) ^ 6) : ℚ) : ℚ_[p]) := by
    rw [map_Δ, disc]; simp [map_mul, map_neg, map_pow, map_ofNat]
  rw [he, Padic.valuation_ratCast,
    padicValRat.mul (by norm_num) (pow_ne_zero _ (by exact_mod_cast prime.ne_zero)),
    padicValRat.pow, padicValRat.neg]
  rw [show (1728 : ℚ) = ((1728 : ℕ) : ℚ) from rfl, padicValRat.of_nat,
    multiplicity_eq_zero_of_not_dvd ne, padicValRat.self prime.one_lt]
  norm_num

private lemma isMin (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (v : VariableChange ℚ_[p])
    (M : WeierstrassCurve ℤ_[p])
    (eq : v • localCurve p = M.map (algebraMap ℤ_[p] ℚ_[p])) :
    6 ≤ (M.Δ : ℚ_[p]).valuation := by
  have dn : (localCurve p).Δ ≠ 0 := fun h => by
    have q := valDisc p hp
    rw [h, Padic.valuation_zero] at q; omega
  have d := congrArg Δ eq
  rw [variableChange_Δ, WeierstrassCurve.map_Δ M, Units.val_inv_eq_inv_val] at d
  change (v.u.val)⁻¹ ^ 12 * (localCurve p).Δ = (M.Δ : ℚ_[p]) at d
  have e := congrArg Padic.valuation d
  rw [Padic.valuation_mul (pow_ne_zero _ (inv_ne_zero v.u.ne_zero)) dn,
    Padic.valuation_pow, Padic.valuation_inv, valDisc p hp] at e
  have pos : 0 ≤ (M.Δ : ℚ_[p]).valuation :=
    (Padic.norm_le_one_iff_val_nonneg _).mp M.Δ.prop
  omega

private noncomputable abbrev cubic (k : Type*) [Field k] : k[X] :=
  X ^ 3 + C 2

private abbrev roots (k : Type*) [Field k] :=
  { x : k // x ^ 3 = -2 }

private lemma sep {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (k : Type*) [Field k] [CharP k p] :
    (cubic k).Separable := by
  have n : ¬p ∣ 3 := by intro d; have := Nat.le_of_dvd (by decide : 0 < 3) d; omega
  have m : ¬p ∣ 2 := by intro d; have := Nat.le_of_dvd (by decide : 0 < 2) d; omega
  simpa [cubic] using
    (Polynomial.separable_X_pow_sub_C' p 3 (-2 : k) n
      (neg_ne_zero.mpr (by exact_mod_cast (CharP.cast_eq_zero_iff k p 2).not.mpr m)))

private def frobR (p : ℕ) [Fact p.Prime] {k : Type*} [Field k] [CharP k p] (x : roots k) :
    roots k :=
  ⟨frobenius k p x.val, by rw [← map_pow, x.2, map_neg, map_ofNat]⟩

private lemma frobPower (p : ℕ) [Fact p.Prime] {k : Type*} [Field k] [CharP k p] (n : ℕ)
    (x : roots k) : ((frobR p)^[n] x).val = x.val ^ (p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',
      show (frobR p ((frobR p)^[n] x)).val = (((frobR p)^[n] x).val) ^ p from rfl, ih, ←
      pow_mul, pow_succ]

private abbrev Fix {α : Type*} (f : α → α) :=
  { x : α // f x = x }

private lemma fixedAll {α : Type*} {f : α → α} (h : ∀ x, f x = x) :
    Nat.card (Fix f) = Nat.card α :=
  Nat.card_congr ⟨Subtype.val, fun x => ⟨x, h x⟩, fun _ => rfl, fun _ => rfl⟩

private lemma fixedNone {α : Type*} {f : α → α} (h : ∀ x, f x ≠ x) :
    Nat.card (Fix f) = 0 := by
  let _trichotomyEmpty : IsEmpty (Fix f) := ⟨fun x => h _ x.prop⟩
  exact Nat.card_of_isEmpty

private lemma period {α : Type*} (f : α → α) (m : ℕ) (hm : ∀ x, f^[m] x = x) (n : ℕ)
    (x : α) : f^[n] x = f^[n % m] x := by
  have h : f^[m] = id := funext hm
  nth_rw 1 [← Nat.mod_add_div n m]
  rw [Function.iterate_add_apply, Function.iterate_mul, h]; simp

private abbrev Cg :=
  ZMod 2 × ZMod 2

private lemma countRoots {k : Type*} [Field k] (e : Option (roots k) ≃ Cg) :
    Finite (roots k) ∧ Nat.card (roots k) = 3 := by
  let _trichotomyRootsFinite : Finite (roots k) :=
    Finite.of_injective (fun x : roots k => e (some x))
      (e.injective.comp (Option.some_injective _))
  have c := Nat.card_congr e; rw [Finite.card_option, Nat.card_prod] at c
  norm_num [Nat.card_eq_fintype_card, ZMod.card] at c; exact ⟨inferInstance, by omega⟩

private instance trichotomyFivePrime : Fact (Nat.Prime 5) :=
  ⟨by decide⟩

private instance trichotomySevenPrime : Fact (Nat.Prime 7) :=
  ⟨by decide⟩

private instance trichotomyThirtyOnePrime : Fact (Nat.Prime 31) :=
  ⟨by decide⟩

private lemma charFive {k : Type*} [Field k] [CharP k 5] (x : roots k) :
    frobR 5 x = x ↔ x.val = 2 := by
  have z : (5 : k) = 0 := CharP.cast_eq_zero k 5
  have nz : (2 : k) ≠ 0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff k 5 2).not.mpr (by decide)
  have xn : x.val ≠ 0 := by
    intro h; have e := x.prop
    rw [h, zero_pow (by decide : 3 ≠ 0)] at e; exact nz (by linear_combination e)
  constructor
  · intro h; have hx := congrArg Subtype.val h; change x.val ^ 5 = x.val at hx
    have four : x.val ^ 4 = 1 := by apply mul_right_cancel₀ xn; linear_combination hx
    apply mul_left_cancel₀ nz; linear_combination x.val * x.prop - four - z
  · intro h; apply Subtype.ext; change x.val ^ 5 = x.val; rw [h]; linear_combination 6 * z

private lemma fiveCount {k : Type*} [Field k] [CharP k 5] (n : ℕ)
    (card : Nat.card (roots k) = 3) :
    Nat.card (Fix ((frobR (k := k) 5)^[n])) = if 2 ∣ n then 3 else 1 := by
  have z : (5 : k) = 0 := CharP.cast_eq_zero k 5
  have twice (x : roots k) : (frobR 5)^[2] x = x := by
    apply Subtype.ext; rw [frobPower]; change x.val ^ 25 = x.val
    calc
      _ = (x.val ^ 3) ^ 8 * x.val := by ring
      _ = _ := by rw [x.prop]; linear_combination 51 * x.val * z
  have per := period (frobR (k := k) 5) 2 twice n
  by_cases even : 2 ∣ n
  · rw [ite_eq_left even,
      fixedAll (fun x => by rw [per, Nat.mod_eq_zero_of_dvd even]; rfl), card]
  · rw [ite_eq_right even]; have one : n % 2 = 1 := by omega
    let rt : roots k := ⟨2, by linear_combination 2 * z⟩
    have iff (x : roots k) : (frobR 5)^[n] x = x ↔ x.val = 2 := by
      rw [per, one, Function.iterate_one, charFive]
    apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨fun a b => ?_⟩, ⟨⟨rt, (iff rt).mpr rfl⟩⟩⟩; apply Subtype.ext
    apply Subtype.ext; exact ((iff a.val).mp a.prop).trans ((iff b.val).mp b.prop).symm

private lemma sevenCount {k : Type*} [Field k] [CharP k 7] (n : ℕ)
    (card : Nat.card (roots k) = 3) :
    Nat.card (Fix ((frobR (k := k) 7)^[n])) = if 3 ∣ n then 3 else 0 := by
  have z : (7 : k) = 0 := CharP.cast_eq_zero k 7
  have nz : (2 : k) ≠ 0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff k 7 2).not.mpr (by decide)
  have xn (x : roots k) : x.val ≠ 0 := by
    intro h; have e := x.prop
    rw [h, zero_pow (by decide : 3 ≠ 0)] at e; exact nz (by linear_combination e)
  have f (x : roots k) : (frobR 7 x).val = 4 * x.val := by
    change x.val ^ 7 = _
    calc
      _ = (x.val ^ 3) ^ 2 * x.val := by ring
      _ = _ := by rw [x.prop]; ring
  have it (m : ℕ) (x : roots k) : ((frobR 7)^[m] x).val = (4 : k) ^ m * x.val := by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', f, ih, pow_succ]; ring
  have tri (x : roots k) : (frobR 7)^[3] x = x :=
    Subtype.ext ((it 3 x).trans (by linear_combination 9 * x.val * z))
  have per := period (frobR (k := k) 7) 3 tri n
  by_cases dv : 3 ∣ n
  · rw [ite_eq_left dv, fixedAll (fun x => by rw [per, Nat.mod_eq_zero_of_dvd dv]; rfl),
      card]
  · rw [ite_eq_right dv]; apply fixedNone; intro x h; rw [per] at h
    have eq := congrArg Subtype.val h; rw [it] at eq
    have c : (4 : k) ^ (n % 3) = 1 := mul_right_cancel₀ (xn x) (eq.trans (one_mul _).symm)
    have a : (3 : k) ≠ 0 := by
      exact_mod_cast (CharP.cast_eq_zero_iff k 7 3).not.mpr (by decide)
    rcases (show n % 3 = 1 ∨ n % 3 = 2 by omega) with m | m
    · rw [m, pow_one] at c; exact a (by linear_combination c)
    · rw [m] at c; exact one_ne_zero (α := k) (by linear_combination c - 2 * z)

private lemma thirtyOneCount {k : Type*} [Field k] [CharP k 31] (n : ℕ)
    (card : Nat.card (roots k) = 3) : Nat.card (Fix ((frobR (k := k) 31)^[n])) = 3 := by
  have z : (31 : k) = 0 := CharP.cast_eq_zero k 31
  have f (x : roots k) : frobR 31 x = x := by
    apply Subtype.ext; change x.val ^ 31 = x.val
    calc
      _ = (x.val ^ 3) ^ 10 * x.val := by ring
      _ = _ := by rw [x.prop]; linear_combination 33 * x.val * z
  have iden : frobR (k := k) 31 = id := funext f
  rw [fixedAll (fun x => by simp [iden]), card]

private def fixedEquiv {α β : Type*} (e : α ≃ β) (f : α → α) (g : β → β)
    (h : ∀ x, e (f x) = g (e x)) : Fix f ≃ Fix g
    where
  toFun x := ⟨e x.val, (h x.val).symm.trans (congrArg e x.prop)⟩
  invFun y := ⟨e.symm y.val, e.injective (by rw [h, e.apply_symm_apply, y.prop])⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv y := Subtype.ext (e.apply_symm_apply _)

private def optionFix {α : Type*} (f : α → α) : Fix (Option.map f) ≃ Option (Fix f)
    where
  toFun
    x :=
    match x with
    | ⟨none, _⟩ => none
    | ⟨some a, h⟩ => some ⟨a, Option.some.inj h⟩
  invFun
    x :=
    match x with
    | none => ⟨none, rfl⟩
    | some a => ⟨some a.val, congrArg some a.prop⟩
  left_inv x := by rcases x with ⟨_ | a, h⟩ <;> rfl
  right_inv x := by cases x <;> rfl

private lemma components {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (e : Option (roots k) ≃ Cg) (σ : Cg ≃+ Cg)
    (action : ∀ a, e (Option.map (frobR p) a) = σ (e a)) (n : ℕ) :
    Nat.card (Fix (σ^[n])) = 1 + Nat.card (Fix ((frobR (k := k) p)^[n])) := by
  have act (a : Option (roots k)) : e (Option.map ((frobR p)^[n]) a) = σ^[n] (e a) := by
    induction n with
    | zero => cases a <;> rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← ih, ← action]; congr 1
      cases a with
      | none => rfl
      | some a => exact congrArg some (Function.iterate_succ_apply' (frobR p) n a)
  have fin : Finite (roots k) := (countRoots e).1
  let _componentFixedFinite : Finite (Fix ((frobR (k := k) p)^[n])) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  rw [← Nat.card_congr (fixedEquiv e (Option.map ((frobR p)^[n])) (σ^[n]) act),
    Nat.card_congr (optionFix _), Finite.card_option, Nat.add_comm]

private lemma residual (p : ℕ) (hp : 5 ≤ p) :
    let W := twist p
    let red := Int.castRingHom (ZMod p)
    X ^ 3 + C (red (W.a₂ / (p : ℤ))) * X ^ 2 + C (red (W.a₄ / (p : ℤ) ^ 2)) * X +
        C (red (W.a₆ / (p : ℤ) ^ 3)) =
      (X ^ 3 + C 2 : Polynomial (ZMod p)) := by
  intro W red; have nz : (p : ℤ) ^ 3 ≠ 0 := by positivity
  change
    X ^ 3 + C (red (0 / (p : ℤ))) * X ^ 2 + C (red (0 / (p : ℤ) ^ 2)) * X +
        C (red ((2 * (p : ℤ) ^ 3) / (p : ℤ) ^ 3)) =
      _
  simp [nz, red]

/-- **Three Tamagawa numbers among ramified quadratic twists of a Mordell curve.**
For a prime $p\ge5$, the quadratic twist of $y^2=x^3+2$ by $p$ has equation
$y^2=x^3+2p^3$. This integral model is minimal at $p$, with discriminant
valuation six. The residual cubic in Tate's algorithm is $T^3+2$ and is separable.

Use the separable residual-cubic step of Tate's algorithm: this minimal model has type
$I_0^*$, with geometric component group of order four and its three nonzero elements
indexed by the three roots, compatibly with residue Frobenius. Use also the identification
of the Tamagawa number after an unramified extension with the number of rational
components. Under these inputs the answer in degree $n$ is one plus the number of roots
fixed by the $n$th power of Frobenius. At five it is four for even degree and two for odd
degree. At seven it is four when three divides the degree and one otherwise. At
thirty-one it is always four. Thus the permutations of the three outer components other
than the identity component are respectively a transposition, a three-cycle and the
identity. No global reduction classification is assumed.

Source: J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/EC2.pdf),
second edition, II, Exercise 5.13, the row with constant term two, p. 69, and §7,
pp. 80–81, the component diagram of type $I_0^*$. The twist family and table are deductions.
-/
public theorem ramified_mordell_twists_tamagawa_trichotomy (p : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) :
    let W : WeierstrassCurve ℤ := ⟨0, 0, 0, 0, 2 * (p : ℤ) ^ 3⟩
    let E := W.map (Int.castRingHom ℚ_[p])
    let red := Int.castRingHom (ZMod p)
    W.Δ = -1728 * (p : ℤ) ^ 6 ∧
      E.Δ.valuation = 6 ∧
        (∀ v : VariableChange ℚ_[p],
            ∀ M : WeierstrassCurve ℤ_[p],
              v • E = M.map (algebraMap ℤ_[p] ℚ_[p]) → 6 ≤ (M.Δ : ℚ_[p]).valuation) ∧
          X ^ 3 + C (red (W.a₂ / (p : ℤ))) * X ^ 2 + C (red (W.a₄ / (p : ℤ) ^ 2)) * X +
                C (red (W.a₆ / (p : ℤ) ^ 3)) =
              (X ^ 3 + C 2 : Polynomial (ZMod p)) ∧
            (X ^ 3 + C 2 : Polynomial (ZMod p)).Separable ∧
              (∀ (K : Type) [Field K] [CharZero K] (u x y : K),
                  u ^ 2 = p →
                    y ^ 2 = x ^ 3 + 2 →
                      (u ^ 3 * y) ^ 2 = (u ^ 2 * x) ^ 3 + 2 * (p : K) ^ 3) ∧
                ∀ (k : Type) [Field k] [CharP k p],
                  let R := { x : k // x ^ 3 = -2 }
                  let G := ZMod 2 × ZMod 2
                  ∀ (e : Option R ≃ G) (σ : G ≃+ G),
                    e none = 0 →
                      (∀ a : R,
                          σ (e (some a)) =
                            e
                              (some
                                ⟨frobenius k p a.val, by
                                  rw [← map_pow, a.prop, map_neg, map_ofNat]⟩)) →
                        ∀ c : ℕ → ℕ,
                          (∀ n, 0 < n → c n = Nat.card { g : G // σ^[n] g = g }) →
                            ∀ n,
                              0 < n →
                                c n = 1 + Nat.card { a : R // a.val ^ (p ^ n) = a.val } ∧
                                  (p = 5 → c n = if 2 ∣ n then 4 else 2) ∧
                                    (p = 7 → c n = if 3 ∣ n then 4 else 1) ∧
                                      (p = 31 → c n = 4) := by
  intro W E red
  refine ⟨disc _, valDisc _ hp, isMin _ hp, residual _ hp, sep hp _, ?_, ?_⟩
  · intro K _ _ u x y h eq; rw [mul_pow, eq, ← h]; ring
  · intro k _ _ R G e σ zero act c hc n hn
    have allAct (a : Option (roots k)) : e (Option.map (frobR p) a) = σ (e a) := by
      cases a with
      | none => simp only [Option.map_none, zero, _root_.map_zero]
      | some a => exact (act a).symm
    have h := components p e σ allAct n; have g := (hc n hn).trans h
    have cn : Nat.card (roots k) = 3 := (countRoots e).2
    refine
      ⟨g.trans
          (congrArg (1 + ·)
            (Nat.card_congr
              (Equiv.subtypeEquivRight
                (fun a : roots k => by rw [Subtype.ext_iff, frobPower])))),
        ?_, ?_, ?_⟩
    · rintro rfl; rw [g, fiveCount n cn]; split_ifs <;> decide
    · rintro rfl; rw [g, sevenCount n cn]; split_ifs <;> decide
    · rintro rfl; rw [g, thirtyOneCount n cn]


end WeierstrassCurve
