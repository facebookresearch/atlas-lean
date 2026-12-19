/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
open scoped BigOperators

/-- The integral equation with quadratic term in the abscissa and linear term in the ordinate. -/
@[expose] public def milneSmallZetaCurve (K : Type*) [CommRing K] : WeierstrassCurve K :=
  ⟨0, -1, 1, 0, 0⟩

private lemma eqn {K : Type*} [Field K] (x y : K) :
    (milneSmallZetaCurve K).toAffine.Equation x y ↔ y ^ 2 + y = x ^ 3 - x ^ 2 := by
  rw [WeierstrassCurve.Affine.equation_iff]; simp [milneSmallZetaCurve, sub_eq_add_neg]

private lemma count {K : Type*} [Field K] [Finite K] (good : (-11 : K) ≠ 0) :
    Nat.card (milneSmallZetaCurve K).toAffine.Point =
      Nat.card {z : K × K // z.2 ^ 2 + z.2 = z.1 ^ 3 - z.1 ^ 2} + 1 := by
  let smallZetaGood : (milneSmallZetaCurve K).IsElliptic := ⟨by
    simp only [milneSmallZetaCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    convert isUnit_iff_ne_zero.mpr good using 1; ring⟩
  rw [WeierstrassCurve.Affine.natCard_point_eq_natCard_affineSolutions_add_one]
  exact congrArg (· + 1) (Nat.card_congr (Equiv.subtypeEquivRight fun z ↦ eqn z.1 z.2))

private abbrev K₀ := ZMod 5
private abbrev K₁ := QuadraticAlgebra K₀ 3 0
private abbrev μ : K₁ := ⟨0,1⟩
private abbrev K₂ := QuadraticAlgebra K₁ μ 0
private instance milneZetaFactFive : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance milneZetaK₁Finite : Fintype K₁ :=
  Fintype.ofEquiv _ (QuadraticAlgebra.equivProd _ _).symm
private instance milneZetaK₂Finite : Fintype K₂ :=
  Fintype.ofEquiv _ (QuadraticAlgebra.equivProd _ _).symm
private instance milneZetaQuadraticRootFree : Fact (∀ x : K₀, x ^ 2 ≠ 3 + 0 * x) := ⟨by decide⟩
private instance milneZetaQuarticRootFree : Fact (∀ x : K₁, x ^ 2 ≠ μ + 0 * x) :=
  ⟨by decide +kernel⟩

private lemma size₂ : Fintype.card K₂ = 625 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd _ _), Fintype.card_prod,
    Fintype.card_congr (QuadraticAlgebra.equivProd _ _), Fintype.card_prod, ZMod.card]

private def deltaX (x : K₂) := 1 + 4 * (x ^ 3 - x ^ 2)
private def fast312 (z : K₂) :=
  let t := z*z; let v := t*t; let w := v*v; let h := w*w; let i := h*h
  let j := i*i; let k := j*j; let l := k*k; l*i*h*w
private def weight (x : K₂) : ℤ :=
  if deltaX x = 0 then 1 else if fast312 (deltaX x) = 1 then 2 else 0

private lemma weight_eq (x : K₂) :
    (Nat.card {y : K₂ // y ^ 2 + y = x ^ 3 - x ^ 2} : ℤ) = weight x := by
  have two : (2:K₂) ≠ 0 := by decide
  have ch : ringChar K₂ ≠ 2 := by
    intro h; have E : (ringChar K₂ : K₂)=0 := ringChar.Nat.cast_ringChar; rw [h] at E; exact two E
  let e : {y : K₂ // y^2+y=x^3-x^2} ≃ {z : K₂ // z^2=deltaX x} :=
    { toFun := fun y ↦ ⟨2*y.1+1,by dsimp [deltaX]; linear_combination 4*y.2⟩
      invFun := fun z ↦ ⟨(z.1-1)/2,by
        have hz := z.2; unfold deltaX at hz; field_simp; linear_combination hz⟩
      left_inv := fun y ↦ Subtype.ext (by field_simp; ring)
      right_inv := fun z ↦ Subtype.ext (by field_simp; ring) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  change (Fintype.card (↑{z : K₂ | z^2=deltaX x}) : ℤ) = _
  rw [← Set.toFinset_card]
  rw [quadraticChar_card_sqrts ch]
  by_cases z : deltaX x=0
  · simp [weight,z]
  · rw [quadraticChar_eq_pow_of_char_ne_two ch z,size₂]
    have p : fast312 (deltaX x)=(deltaX x)^312 := by unfold fast312; ring
    simp [weight,z,p]; split <;> norm_num

private lemma bigCount : Nat.card {z : K₂ × K₂ // z.2 ^ 2 + z.2 = z.1 ^ 3 - z.1 ^ 2} = 594 := by
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun (x y : K₂) ↦ y^2+y=x^3-x^2)),
    Nat.card_sigma]
  zify; simp_rw [weight_eq]
  decide +kernel

private lemma rootNorm (p a : ℤ) (h : a ^ 2 < 4 * p) (z : ℂ)
    (e : z ^ 2 - a * z + p = 0) : ‖z‖ ^ 2 = p := by
  have r : z.re*z.re-z.im*z.im-a*z.re+p=0 := by
    simpa [pow_two,Complex.mul_re,Complex.mul_im] using congrArg Complex.re e
  have i : z.re*z.im+z.im*z.re-a*z.im=0 := by
    simpa [pow_two,Complex.mul_re,Complex.mul_im] using congrArg Complex.im e
  have nz : z.im ≠ 0 := by
    intro hz; rw [hz] at r; norm_num at r
    nlinarith [sq_nonneg (2*z.re-a), (show (a:ℝ)^2<4*p by exact_mod_cast h)]
  have u : 2*z.re=a := by apply (mul_right_cancel₀ nz); nlinarith
  rw [Complex.sq_norm,Complex.normSq_apply]; nlinarith [congrArg (· * z.re) u]

/-- **Four local zeta numerators and the point count over a field of 625 elements.**
For the cubic y²+y=x³−x² the traces at 2, 3, 5 and 7 are −2, −1, 1 and −2. Thus each local
numerator is 1−aT+pT² with that trace $a$; its inverse roots have absolute value √p. Over $\mathbb
F_{625}$ the curve has $595$ points. The earlier rational order-five example and its count at
thirteen are taken as known.

Source: The four local factors and extension-field count were posed as an exercise in J. S.
Milne, *Elliptic Curves*, second edition, IV, Exercise 9.13, p. 157, with Theorem 9.10,
p. 156, <https://www.jmilne.org/math/Books/EC2.pdf#page=162>. -/
public theorem milne_four_zeta_numerators_and_count_625 :
    (∀ (p : ℕ) [Fact p.Prime] (a : ℤ),
      (p, a) ∈ ([(2, -2), (3, -1), (5, 1), (7, -2)] : List (ℕ × ℤ)) →
      (milneSmallZetaCurve (ZMod p)).toAffine.frobeniusTrace = a ∧
      ∀ z : ℂ, z ^ 2 - a * z + p = 0 → ‖z‖ ^ 2 = p) ∧
    (∀ (K : Type*) [Field K] [Fintype K], Fintype.card K = 625 →
      Nat.card (milneSmallZetaCurve K).toAffine.Point = 595) := by
  constructor
  · intro p hp a ha; simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ha
    rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals constructor
    any_goals (intro z e; exact rootNorm _ _ (by decide) z e)
    · let actualPrime : Fact (Nat.Prime 2) := ⟨by decide⟩
      rw [WeierstrassCurve.Affine.frobeniusTrace_eq,
        count (K := ZMod 2) (by exact (by decide : (-11:ZMod 2)≠0)),
        Nat.card_eq_fintype_card,ZMod.card,Nat.card_eq_fintype_card]
      exact (by decide +kernel : (2:ℤ)+1-
        (Fintype.card {z : ZMod 2 × ZMod 2 // z.2^2+z.2=z.1^3-z.1^2}+1:ℕ)=-2)
    · let actualPrime : Fact (Nat.Prime 3) := ⟨by decide⟩
      rw [WeierstrassCurve.Affine.frobeniusTrace_eq,
        count (K := ZMod 3) (by exact (by decide : (-11:ZMod 3)≠0)),
        Nat.card_eq_fintype_card,ZMod.card,Nat.card_eq_fintype_card]
      exact (by decide +kernel : (3:ℤ)+1-
        (Fintype.card {z : ZMod 3 × ZMod 3 // z.2^2+z.2=z.1^3-z.1^2}+1:ℕ)=-1)
    · let actualPrime : Fact (Nat.Prime 5) := ⟨by decide⟩
      rw [WeierstrassCurve.Affine.frobeniusTrace_eq,
        count (K := ZMod 5) (by exact (by decide : (-11:ZMod 5)≠0)),
        Nat.card_eq_fintype_card,ZMod.card,Nat.card_eq_fintype_card]
      exact (by decide +kernel : (5:ℤ)+1-
        (Fintype.card {z : ZMod 5 × ZMod 5 // z.2^2+z.2=z.1^3-z.1^2}+1:ℕ)=1)
    · let actualPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
      rw [WeierstrassCurve.Affine.frobeniusTrace_eq,
        count (K := ZMod 7) (by exact (by decide : (-11:ZMod 7)≠0)),
        Nat.card_eq_fintype_card,ZMod.card,Nat.card_eq_fintype_card]
      exact (by decide +kernel : (7:ℤ)+1-
        (Fintype.card {z : ZMod 7 × ZMod 7 // z.2^2+z.2=z.1^3-z.1^2}+1:ℕ)=-2)
  · intro K _ _ h
    let e := FiniteField.ringEquivOfCardEq (K := K) (K' := K₂) (h.trans size₂.symm)
    have nz : (-11:K) ≠ 0 := fun t ↦ (by decide : (-11:K₂) ≠ 0) (by
      simpa only [map_neg,map_ofNat,map_zero] using congrArg e t)
    rw [count nz,← show 594+1=595 by decide,← bigCount]
    congr 1; apply Nat.card_congr; apply Equiv.subtypeEquiv (e.toEquiv.prodCongr e.toEquiv)
    intro x; simp only [Equiv.prodCongr_apply]
    change _ ↔ e x.2 ^ 2 + e x.2 = e x.1 ^ 3 - e x.1 ^ 2
    rw [← map_pow,← map_add,← map_pow,← map_pow,← map_sub, e.injective.eq_iff]

end
end MetaMathlibExt
