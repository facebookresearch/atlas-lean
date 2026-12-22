/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.JacobiSum.QuarticGaussian
public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
import MathlibExt.NumberTheory.GaussianIntPrimeBasics
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Tactic

/-!
# Gauss's exact prime count on the lemniscatic cubic

## References

* J. S. Milne, *Elliptic Curves*, second edition, IV, §9, Gauss 1814.
-/
open Finset WeierstrassCurve
namespace GaussianInt
private abbrev G :=
  GaussianInt

private abbrev j : G :=
  ⟨0, 1⟩

private def small (z : G) :=
  z = 0 ∨ z = 1 ∨ z = -1 ∨ z = j ∨ z = -j

private lemma smallUnit {z : G} : small z ↔ z = 0 ∨ IsUnit z := by
  rw [gaussianInt_isUnit_iff]; rfl

private lemma smallMul {x y : G} (hx : small x) (hy : small y) : small (x * y) := by
  rw [smallUnit] at *; rcases hx with rfl | hx
  · simp
  rcases hy with rfl | hy
  · simp
  exact Or.inr (hx.mul hy)

private lemma smallNorm {x y : G} (hx : small x) (hy : small y) :
    (x - y).norm.natAbs ≤ 4 := by
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

private noncomputable abbrev reH : G →+ ℤ :=
  { toFun := fun z => z.re, map_zero' := rfl, map_add' := fun _ _ => rfl }

private lemma smallTrace {x : G} (hx : small x) (b : ℤ) (hb : (b : G) = x ^ 2) :
    (1 + b) * x.re = 2 * x.re := by
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> have eq := congrArg Zsqrtd.re hb <;>
        change b = _ at eq <;>
      rw [eq] <;>
    decide +kernel

variable {p : ℕ} [Fact p.Prime]

private abbrev F (p : ℕ) :=
  ZMod p

private noncomputable abbrev φ (p : ℕ) [Fact p.Prime] :=
  quadraticChar (F p)

private lemma character (π : G) (hN : π.norm = p) (hp : p % 4 = 1) :
    ∃ χ : MulChar (F p) G,
      (∀ t : ℤ, π ∣ (t : G) ^ ((p - 1) / 4) - χ (t : F p)) ∧
        ∀ t : F p, χ t ^ 2 = ((φ p t : ℤ) : G) := by
  classical
  let I := Ideal.span { π }; have pp := (Fact.out : Nat.Prime p)
  have five : 5 ≤ p := by have := pp.two_le; omega
  have pr : Prime π := gaussianInt_prime_of_natAbs_norm_prime (by simpa [hN] using pp)
  have mx : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible pr.irreducible
  let Q := G ⧸ I; let fd := Ideal.Quotient.field I
  let r : G →+* Q := Ideal.Quotient.mk I
  have hdiv : π ∣ (p : G) :=
    ⟨star π, by simpa only [hN, Int.cast_natCast] using Zsqrtd.norm_eq_mul_conj π⟩
  have pzero : (p : Q) = 0 := by
    rw [← map_natCast r p]
    exact (Ideal.Quotient.eq_zero_iff_dvd π _).mpr hdiv
  have cp : CharP Q p := (CharP.ringChar_of_prime_eq_zero pp pzero) ▸ ringChar.charP Q
  let emb : F p →+* Q := ZMod.castHom dvd_rfl Q; let k := (p - 1) / 4
  have cover : 4 * k = p - 1 := by dsimp [k]; omega
  have half : k * 2 = p / 2 := by dsimp [k]; omega
  have kp : k ≠ 0 := by dsimp [k]; omega
  have inj {x y : G} (sx : small x) (sy : small y) (eq : r x = r y) : x = y := by
    have dv :=
      (Ideal.Quotient.eq_zero_iff_dvd π (x - y)).mp
        (by change r (x - y) = 0; rw [map_sub, eq, sub_self])
    have dv' := map_dvd (Zsqrtd.normMonoidHom (d := -1)) dv
    change π.norm ∣ (x - y).norm at dv'; rw [hN] at dv'
    have dn := Int.natAbs_dvd_natAbs.mpr dv'; rw [Int.natAbs_natCast] at dn
    apply sub_eq_zero.mp; apply GaussianInt.norm_eq_zero.mp; by_contra nz
    have le := Nat.le_of_dvd (Int.natAbs_pos.mpr nz) dn; have bound := smallNorm sx sy
    omega
  have lj : (r j) ^ 2 = -1 := by
    rw [← map_pow, show j ^ 2 = -1 by decide, map_neg, map_one]
  have lift (x : F p) : ∃ z : G, small z ∧ r z = emb (x ^ k) := by
    by_cases zero : x = 0
    · exact ⟨0, Or.inl rfl, by simp [zero, kp]⟩
    · let y := emb (x ^ k)
      have four : y ^ 4 = 1 := by
        change (emb (x ^ k)) ^ 4 = 1
        rw [← map_pow, ← pow_mul, mul_comm k 4, cover, ZMod.pow_card_sub_one_eq_one zero,
          map_one]
      have signs : (y ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact four
      rcases sq_eq_one_iff.mp signs with e | e
      · rcases sq_eq_one_iff.mp e with e | e
        · exact ⟨1, Or.inr (Or.inl rfl), (map_one r).trans e.symm⟩
        · exact ⟨-1, Or.inr (Or.inr (Or.inl rfl)), (by simp [← e] : r (-1) = y)⟩
      · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (e.trans lj.symm) with e | e
        · exact ⟨j, Or.inr (Or.inr (Or.inr (Or.inl rfl))), e.symm⟩
        · exact ⟨-j, Or.inr (Or.inr (Or.inr (Or.inr rfl))), (map_neg r j).trans e.symm⟩
  choose f sf rf using lift
  let χ : MulChar (F p) G :=
    { toFun := f, map_one' := inj (sf 1) (Or.inr (Or.inl rfl)) (by simp [rf]),
      map_mul' := fun x y =>
        inj (sf _) (smallMul (sf _) (sf _))
          (by rw [rf, map_mul, mul_pow, map_mul, rf, rf]),
      map_nonunit' := fun x hx => by
        have e := of_not_not (mt Ne.isUnit hx)
        change f x = 0; apply inj (sf _) (Or.inl rfl); simp [rf, e, kp] }
  refine ⟨χ, ?_, ?_⟩
  · intro t; apply (Ideal.Quotient.eq_zero_iff_dvd ..).mp; change r (_ - f _) = 0
    rw [map_sub, map_pow, map_intCast, rf, map_pow, map_intCast, sub_self]
  · intro t; have ch : ringChar (F p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    have eu := quadraticChar_eq_pow_of_char_ne_two' ch t; rw [ZMod.card, ← half] at eu
    have tr : small ((φ p t : ℤ) : G) := by
      by_cases z : t = 0
      · simp [z, φ, small]
      · rcases quadraticChar_dichotomy z with v | v <;>
            change quadraticChar (F p) t = _ at v <;>
          simp [φ, v, small]
    apply inj (by change small (f t ^ 2); rw [pow_two]; exact smallMul (sf t) (sf t)) tr
    change r (f t ^ 2) = _
    rw [map_pow, rf, ← map_pow, ← pow_mul, ← eu, map_intCast, map_intCast]

private noncomputable abbrev W (p : ℕ) : WeierstrassCurve (F p) :=
  ⟨0, 0, 0, 4, 0⟩

private lemma baseCount (hp : p ≠ 2) :
    (Nat.card (W p).toAffine.Point : ℤ) = (p : ℤ) + 1 + ∑ x : F p, φ p (x ^ 3 + 4 * x) := by
  classical
  have nz : (2 : F p) ≠ 0 := fun h =>
    hp
      ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have wd : (W p).Δ = -2 ^ 12 := by
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have wel : (W p).IsElliptic :=
    ⟨isUnit_iff_ne_zero.mpr (wd.trans_ne (neg_ne_zero.mpr (pow_ne_zero _ nz)))⟩
  have ch : ringChar (F p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  rw [WeierstrassCurve.Affine.natCard_point_eq_natCard_affineSolutions_add_one,
    Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (W p).toAffine.Equation),
    Nat.card_sigma]
  push_cast
  have f (x : F p) :
    (Nat.card { y // (W p).toAffine.Equation x y } : ℤ) = φ p (x ^ 3 + 4 * x) + 1 := by
    have eq (y : F p) : (W p).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + 4 * x := by
      simp [W, WeierstrassCurve.Affine.equation_iff]
    rw [Nat.card_congr (Equiv.subtypeEquivRight eq)]
    change (Nat.card ↥{y : F p | y ^ 2 = x ^ 3 + 4 * x} : ℤ) = _
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    exact quadraticChar_card_sqrts ch _
  simp only [f, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ZMod.card, mul_one]
  ring

private lemma sumFib {M : Type*} [AddCommMonoid M] (g : F p → F p) (f : F p → M) :
    ∑ x, f (g x) = ∑ z, (Fintype.card { x // g x = z }) • f z := by
  classical rw [← Fintype.sum_fiberwise g (fun x => f (g x))]; apply sum_congr rfl
  intro z _
  calc
    _ = ∑ _ : { x // g x = z }, f z := sum_congr rfl fun i _ => congrArg f i.property
    _ = _ := by rw [sum_const, card_univ]

private lemma fiberCount (ch : ringChar (F p) ≠ 2) (z : F p) :
    (Fintype.card { x : F p // x ^ 2 = z } : ℤ) = 1 + φ p z := by
  change (Fintype.card ↥{x : F p | x ^ 2 = z} : ℤ) = _
  rw [← Set.toFinset_card, quadraticChar_card_sqrts ch, add_comm]

private lemma splitSum (hp : p % 4 = 1) (π : G) (hN : π.norm = p)
    (prim : (⟨2, 2⟩ : G) ∣ π - 1) : ∑ x : F p, φ p (x ^ 3 + 4 * x) = -2 * π.re := by
  classical
  have ch : ringChar (F p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have nz : (2 : F p) ≠ 0 := fun e => by
    have dv := (ZMod.natCast_eq_zero_iff 2 p).mp e
    have := Nat.le_of_dvd (by decide : 0 < 2) dv; have := (Fact.out : p.Prime).two_le
    omega
  obtain ⟨χ, cong, sq⟩ := character π hN hp
  have smallχ (x : F p) : small (χ x) := by
    rw [smallUnit]; by_cases e : x = 0
    · exact Or.inl (e ▸ χ.map_zero)
    · exact Or.inr ((isUnit_iff_ne_zero.mpr e).map χ)
  have nontriv : χ ≠ 1 := by
    intro h; obtain ⟨x, hx⟩ := quadraticChar_exists_neg_one ch
    have n : x ≠ 0 := by intro e; simp [e] at hx
    have e := sq x; rw [h, MulChar.one_apply (isUnit_iff_ne_zero.mpr n)] at e
    change (1 : G) ^ 2 = (quadraticChar (F p) x : G) at e; rw [hx] at e; norm_num at e
  let w := fun z : F p => z * (1 - z); have scale : (4 : F p) = 2 ^ 2 := by norm_num
  have card (z : F p) : (Fintype.card { x // w x = z } : ℤ) = 1 + φ p (1 - 4 * z) := by
    let e : { x // w x = z } ≃ { y : F p // y ^ 2 = 1 - 4 * z } :=
      {
        toFun := fun x =>
          ⟨2 * x.val - 1, by
            have e := x.property; change x.val * (1 - x.val) = z at e
            linear_combination -4 * e⟩,
        invFun := fun y =>
          ⟨(y.val + 1) / 2, by dsimp [w]; field_simp; linear_combination -y.property⟩,
        left_inv := fun x => by ext; field_simp; ring,
        right_inv := fun y => by ext; field_simp; ring }
    rw [Fintype.card_congr e]; exact fiberCount ch _
  have jac : jacobiSum χ χ = ∑ z : F p, (φ p (1 - 4 * z) : G) * χ z := by
    change (∑ z : F p, χ z * χ (1 - z)) = _; simp_rw [← map_mul]
    change (∑ z, χ (w z)) = _; rw [sumFib w χ]
    have term (z : F p) :
      Fintype.card { x // w x = z } • χ z = χ z + (φ p (1 - 4 * z) : G) * χ z := by
      rw [nsmul_eq_mul]; have e := congrArg (fun i : ℤ => (i : G)) (card z)
      push_cast at e; rw [e]; ring
    simp_rw [term]; rw [sum_add_distrib, MulChar.sum_eq_zero_of_ne_one nontriv, zero_add]
  have pull (x : F p) : φ p (x ^ 3 + 4 * x) = reH (χ (x ^ 2)) * φ p (x ^ 2 + 4) := by
    rw [show x ^ 3 + 4 * x = x * (x ^ 2 + 4) by ring, map_mul, map_pow, sq]; rfl
  have trace : ∑ x : F p, φ p (x ^ 3 + 4 * x) = 2 * ∑ z : F p, (χ z).re * φ p (z + 4) := by
    simp_rw [pull]
    rw [sumFib (fun x : F p => x ^ 2) (fun z => reH (χ z) * φ p (z + 4)), mul_sum]
    apply sum_congr rfl; intro z _; rw [nsmul_eq_mul, fiberCount ch]
    change (1 + φ p z) * ((χ z).re * φ p (z + 4)) = _
    rw [← mul_assoc, smallTrace (smallχ z) _ (sq z).symm]; ring
  have h16 : χ (16 : F p) = 1 := by
    rw [show (16 : F p) = ((2 : F p) ^ 2) ^ 2 by
    norm_num, map_pow, map_pow, sq]
    exact_mod_cast quadraticChar_sq_one nz
  have φ4 : φ p 4 = 1 := by rw [scale]; exact quadraticChar_sq_one' nz
  let e : F p ≃ F p :=
    Equiv.mulLeft₀ (-16) (by
      rw [show (-16 : F p) = -(2 ^ 4) by norm_num]
      exact neg_ne_zero.mpr (pow_ne_zero _ nz))
  have comp : ∑ z : F p, (φ p (z + 4) : G) * χ z = χ (-1) * jacobiSum χ χ := by
    rw [← e.sum_comp (fun z : F p => (φ p (z + 4) : G) * χ z), jac, mul_sum]
    apply sum_congr rfl; intro z _; change (φ p (-16 * z + 4) : G) * χ (-16 * z) = _
    rw [show (-16 : F p) * z + 4 = 4 * (1 - 4 * z) by ring, map_mul, φ4, one_mul,
      show (-16 : F p) * z = (-1) * (16 * z) by
    ring, map_mul, map_mul, h16, one_mul]
    ring
  rw [jacobiSum_quartic_eq_neg_mul hp π hN prim χ cong] at comp
  have sign : χ (-1) ^ 2 = 1 := by rw [← map_pow]; simp
  have cmp : (∑ z : F p, (φ p (z + 4) : G) * χ z) = -π := by
    rw [comp]
    linear_combination -π * sign
  have re := congrArg reH cmp; rw [map_sum, map_neg] at re
  have realTerm (z : F p) : reH ((φ p (z + 4) : G) * χ z) = (χ z).re * φ p (z + 4) := by
    change (((φ p (z + 4) : ℤ) : G) * χ z).re = _; simp [Zsqrtd.re_mul, mul_comm]
  rw [trace,
    show (∑ z : F p, (χ z).re * φ p (z + 4)) = -π.re by
      simpa only [realTerm, show reH π = π.re from rfl] using re]
  ring

/-- **Gauss’s point count for the lemniscatic cubic.**
For an odd prime $p$, count the points of $y^2=x^3+4x$ over the prime field, including the
point at infinity. When $p$ is three modulo four the count is $p+1$. When $p$ is one modulo
four, take a Gaussian factor $a+bi$ of norm $p$ congruent to one modulo $2+2i$. The count is
$(a-1)^2+b^2$, equivalently the Frobenius trace is $2a$; conjugating the factor does not
change the answer.

Source: J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/EC2.pdf), second
edition, IV §9, “Gauss 1814,” p. 158. The count refers to the smooth projective elliptic
curve.
-/
public theorem gauss_lemniscatic_prime_count_from_primary_gaussian_factor (p : ℕ)
    [Fact p.Prime] (hp : p ≠ 2) :
    let W : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, 4, 0⟩
    let N := (Nat.card W.toAffine.Point : ℤ)
    (p % 4 = 3 → N = p + 1) ∧
      (p % 4 = 1 →
        ∀ π : GaussianInt,
          π.norm = p →
            (⟨2, 2⟩ : GaussianInt) ∣ π - 1 →
              N = (π - 1).norm ∧
                N = (π.re - 1) ^ 2 + π.im ^ 2 ∧
                  N = (star π - 1).norm ∧ (p : ℤ) + 1 - N = 2 * π.re) := by
  intro W N; have e := baseCount hp; change N = _ at e; constructor
  · intro h
    have v : ∑ x : F p, φ p (x ^ 3 + 4 * x) = 0 := by
      apply quadraticChar_sum_comp_eq_zero_of_odd
      · simp [FiniteField.isSquare_neg_one_iff, ZMod.card, h]
      · intro x; ring
    rw [e, v, add_zero]
  · intro h π n pr; rw [splitSum h π n pr] at e
    have norm : π.re ^ 2 + π.im ^ 2 = (p : ℤ) := by rw [← n]; simp [Zsqrtd.norm, pow_two]
    simp only [Zsqrtd.norm, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_one, Zsqrtd.im_one,
      Zsqrtd.re_star, Zsqrtd.im_star]; refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [norm, e]


end GaussianInt
