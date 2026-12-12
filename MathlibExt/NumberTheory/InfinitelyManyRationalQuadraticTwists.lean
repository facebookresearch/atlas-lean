/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
# Prime-indexed quadratic twists over the rationals

The discriminant of the twist by $d$ is $d^6$ times the original discriminant. Under a
rational Weierstrass isomorphism its valuation at a prime changes by a multiple of twelve.
These two facts separate twists by distinct positive primes even at the exceptional
$j$-invariants. Over the algebraic closure the square root gives the coordinate change.
-/

namespace MathlibExt.NumberTheory
open WeierstrassCurve

/-- **Every smooth rational short curve has infinitely many geometrically isomorphic twists.**
The positive primes index models no two of which have a rational Weierstrass change of
variables between them. Neither the cubic coefficient nor the constant coefficient is
assumed nonzero individually.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2017, Lecture 8, §8.5,
p. 5, footnote 1, <https://math.mit.edu/classes/18.783/2017/LectureNotes8.pdf>.
The prime-indexed witness and discriminant argument are derived here for short models. -/
public theorem infinitely_many_rational_quadratic_twists (A B : ℚ) :
    let E : WeierstrassCurve ℚ := ⟨0,0,0,A,B⟩
    let T (d : ℕ) : WeierstrassCurve ℚ := ⟨0,0,0,(d:ℚ)^2*A,(d:ℚ)^3*B⟩
    E.IsElliptic → Set.Infinite {p : ℕ | p.Prime} ∧
      (∀ p : ℕ, p.Prime → (T p).IsElliptic ∧
        ∃ C : VariableChange (AlgebraicClosure ℚ), C • (T p).baseChange (AlgebraicClosure ℚ) =
          E.baseChange (AlgebraicClosure ℚ)) ∧
      ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ C : VariableChange ℚ, C • T p ≠ T q := by
  intro E T he
  have delta (d : ℕ) : (T d).Δ = (d:ℚ)^6*E.Δ := by
    simp [T,E,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]; ring
  have enz := he.isUnit.ne_zero
  refine ⟨Nat.infinite_setOfPred_prime,?_,?_⟩
  · intro p hp
    have nz : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    refine ⟨(isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr ?_),?_⟩
    · rw [delta]; exact mul_ne_zero (pow_ne_zero 6 nz) enz
    obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (p : AlgebraicClosure ℚ) (n := 2) (by decide)
    have sn : s ≠ 0 := fun z ↦ by
      have nonzero : (p : AlgebraicClosure ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      apply nonzero; rw [← hs,z]; norm_num
    let u := Units.mk0 s sn
    refine ⟨⟨u,0,0,0⟩,?_⟩
    ext <;> simp [E,T,baseChange,WeierstrassCurve.map,variableChange_a₁,variableChange_a₂,
      variableChange_a₃,variableChange_a₄,variableChange_a₆,u,← hs] <;> field_simp
  · intro p q hp hq ne C iso
    have h := congrArg WeierstrassCurve.Δ iso
    rw [variableChange_Δ,delta,delta] at h
    have e : (C.u⁻¹ : ℚˣ).val^12*(p:ℚ)^6 = (q:ℚ)^6 :=
      mul_right_cancel₀ enz (by simpa only [mul_assoc] using h)
    let : Fact p.Prime := ⟨hp⟩; let : Fact q.Prime := ⟨hq⟩
    have v := congrArg (padicValRat p) e
    have zero : padicValRat p (q:ℚ)=0 := by
      rw [padicValRat.of_nat,
        multiplicity_eq_zero_of_not_dvd ((Nat.prime_dvd_prime_iff_eq hp hq).not.mpr ne)]; rfl
    have pn : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [padicValRat.mul (pow_ne_zero _ (Units.ne_zero _)) (pow_ne_zero _ pn),
      padicValRat.pow,padicValRat.pow,padicValRat.pow,padicValRat.self hp.one_lt,zero] at v
    omega

end MathlibExt.NumberTheory
