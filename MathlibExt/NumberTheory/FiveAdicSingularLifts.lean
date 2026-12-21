/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.WeierstrassSingularPoints
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Tactic

/-!
# Lifts of a cusp and a node at five

## References

* J. S. Milne, *Elliptic Curves*, second edition, Exercise 3.3.
-/
namespace WeierstrassCurve
open Polynomial IntermediateField
open scoped IntermediateField
local instance singularLiftsFivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev short {R : Type*} [CommRing R] (a b : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, a, b⟩

private lemma minimalSmallDiscr {E : WeierstrassCurve ℚ_[5]} (nz : E.Δ ≠ 0)
    (small : E.Δ.valuation < 12) (C : VariableChange ℚ_[5])
    (integ : IsIntegral ℤ_[5] (C • E)) : E.Δ.valuation ≤ (C • E).Δ.valuation := by
  obtain ⟨r, e⟩ := Δ_integral_of_isIntegral ℤ_[5] (C • E)
  have pos := (Padic.norm_le_one_iff_val_nonneg (p := 5) r.val).mp r.property
  change (r : ℚ_[5]) = (C • E).Δ at e; rw [e] at pos
  have changeVal :
    (C • E).Δ.valuation = 12 * (((C.u⁻¹).val : ℚ_[5]).valuation) + E.Δ.valuation := by
    rw [variableChange_Δ, Padic.valuation_mul (pow_ne_zero 12 (Units.ne_zero C.u⁻¹)) nz,
      Padic.valuation_pow]
    rfl
  rw [changeVal] at pos ⊢; omega

private lemma valDiscr (a b : ℤ) {d : ℤ} (e : (short a b).Δ = d) (v : ℕ)
    (hv : padicValInt 5 d = v) : (short (a : ℚ_[5]) (b : ℚ_[5])).Δ.valuation = v := by
  have h := congrArg (Int.castRingHom ℚ_[5]) e
  change (Int.castRingHom ℚ_[5]) (short a b).Δ = _ at h
  rw [← WeierstrassCurve.map_Δ] at h
  change (short (a : ℚ_[5]) (b : ℚ_[5])).Δ = (d : ℚ_[5]) at h
  rw [h, Padic.valuation_intCast, hv]

private lemma nonlift (x y : ℤ_[5]) (hx : PadicInt.toZMod x = 1)
    (hy : PadicInt.toZMod y = 0) : y ^ 2 ≠ x ^ 3 - 3 * x + 7 := by
  have divisor (w : ℤ_[5]) (hw : PadicInt.toZMod w = 0) : (5 : ℤ_[5]) ∣ w := by
    change ((5 : ℕ) : ℤ_[5]) ∣ w
    rw [← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff]; intro un
    exact (un.map PadicInt.toZMod).ne_zero hw
  obtain ⟨s, hs⟩ := divisor (x - 1) (by simp [hx]); obtain ⟨t, ht⟩ := divisor y hy
  have ex : x = 1 + 5 * s := by linear_combination hs
  intro eq; rw [ex, ht] at eq
  have zero : (5 : ℤ_[5]) * (5 * t ^ 2 - 25 * s ^ 3 - 15 * s ^ 2 - 1) = 0 := by
    linear_combination eq
  have z := (mul_eq_zero.mp zero).resolve_left (by norm_num)
  have bad := congrArg (PadicInt.toZMod (p := 5)) z
  simp only [map_sub, map_mul, map_pow, map_one, map_zero, map_ofNat] at bad
  have h : (5 : ZMod 5) = 0 := rfl; have j : (25 : ZMod 5) = 0 := rfl
  have k : (15 : ZMod 5) = 0 := rfl
  rw [h, j, k] at bad; norm_num at bad

private lemma scaleCusp {L : Type*} [Field L] [CharZero L] (π : L) (eq : π ^ 3 = 5) :
    ∃ C : VariableChange L, C • short (0 : L) 25 = short (0 : L) 1 := by
  have ne : π ≠ 0 := by rintro rfl; norm_num at eq
  let C : VariableChange L := ⟨Units.mk0 π ne, 0, 0, 0⟩
  refine ⟨C, ?_⟩; ext <;> simp [C, short, variableChange_def]
  field_simp; linear_combination -(π ^ 3 + 5) * eq

/--
**At five the cusp of $y^2=x^3+25$ lifts, while two models with the same node have different
lifting behaviour.**
Over $\mathbb Q_5$ let $E_1:y^2=x^3+25$, $E_2:y^2=x^3-3x+27$ and $E_3:y^2=x^3-3x+7$; their
discriminants have $5$-adic valuations $4$, $2$ and $1$, each minimal among integral models. $E_1$
reduces to a cusp at $(0,0)$ and acquires good reduction after adjoining a cube root of $5$; $E_2$
and $E_3$ have the same reduction, with a node at $(1,0)$.

Source: posed as an exercise in J. S. Milne, [*Elliptic Curves*, second edition](https://www.jmilne.org/math/Books/EC2.pdf), Chapter II, Exercise 3.3(a,b), p. 61. The three models, coordinates of the lifts and the obstruction modulo 25 are derived here.
-/
public theorem five_adic_singular_fibres_with_and_without_lifts :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let W (R : Type) [CommRing R] (a b : R) : WeierstrassCurve R := ⟨0, 0, 0, a, b⟩
    let E₁ := W ℚ_[5] 0 25
    let E₂ := W ℚ_[5] (-3) 27
    let E₃ := W ℚ_[5] (-3) 7
    E₁.Δ.valuation = 4 ∧
      E₂.Δ.valuation = 2 ∧
        E₃.Δ.valuation = 1 ∧
          (∀ E ∈ ({ E₁, E₂, E₃ } : Set (WeierstrassCurve ℚ_[5])),
              ∀ C : VariableChange ℚ_[5],
                IsIntegral ℤ_[5] (C • E) → E.Δ.valuation ≤ (C • E).Δ.valuation) ∧
            (W (AlgebraicClosure (ZMod 5)) 0 25).IsCusp 0 0 ∧
              (W (AlgebraicClosure (ZMod 5)) (-3) 27).IsNode 1 0 ∧
                W (ZMod 5) (-3) 27 = W (ZMod 5) (-3) 7 ∧
                  E₁.toAffine.Nonsingular 0 5 ∧
                    E₂.toAffine.Nonsingular 1 5 ∧
                      PadicInt.toZMod (5 : ℤ_[5]) = 0 ∧
                        (∀ x y : ℤ_[5],
                            PadicInt.toZMod x = 1 →
                              PadicInt.toZMod y = 0 → y ^ 2 ≠ x ^ 3 - 3 * x + 7) ∧
                          (∃ π : AlgebraicClosure ℚ,
                              π ^ 3 = 5 ∧
                                ∃ C : VariableChange ℚ⟮π⟯, C • W ℚ⟮π⟯ 0 25 = W ℚ⟮π⟯ 0 1) ∧
                            (W (ZMod 5) 0 1).Δ ≠ 0 := by
  intro W E₁ E₂ E₃
  have v1 : E₁.Δ.valuation = 4 :=
    valDiscr 0 25 (d := -270000) (by decide +kernel) 4
      (by unfold padicValInt; apply multiplicity_eq_of_dvd_of_not_dvd <;> decide +kernel)
  have v2 : E₂.Δ.valuation = 2 :=
    valDiscr (-3) 27 (d := -313200) (by decide +kernel) 2
      (by unfold padicValInt; apply multiplicity_eq_of_dvd_of_not_dvd <;> decide +kernel)
  have v3 : E₃.Δ.valuation = 1 :=
    valDiscr (-3) 7 (d := -19440) (by decide +kernel) 1
      (by unfold padicValInt; apply multiplicity_eq_of_dvd_of_not_dvd <;> decide +kernel)
  refine
    ⟨v1, v2, v3, ?_, ?_, ?_, by ext <;> decide +kernel, ?_, ?_, by
      change PadicInt.toZMod (5 : ℤ_[5]) = 0; rw [map_ofNat]; decide, nonlift, ?_, by
      decide +kernel⟩
  · intro E h C int
    have go (T : WeierstrassCurve ℚ_[5]) (h0 : 0 < T.Δ.valuation)
      (h12 : T.Δ.valuation < 12) :=
      minimalSmallDiscr (E := T) (by intro e; rw [e, Padic.valuation_zero] at h0; omega)
        h12
    rcases h with rfl | rfl | h
    · exact go _ (by rw [v1]; decide) (by rw [v1]; decide) C int
    · exact go _ (by rw [v2]; decide) (by rw [v2]; decide) C int
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact go _ (by rw [v3]; decide) (by rw [v3]; decide) C int
  · let F := AlgebraicClosure (ZMod 5)
    have z : (25 : F) = 0 := by
      simpa [map_ofNat] using
        congrArg (algebraMap (ZMod 5) F) (show (25 : ZMod 5) = 0 by decide)
    rw [z]
    apply isCusp_of_singular <;>
      norm_num [W, Affine.equation_iff, Affine.nonsingular_iff', c₄, b₂, b₄]
  · let F := AlgebraicClosure (ZMod 5)
    have z : (27 : F) = 2 := by
      simpa [map_ofNat] using
        congrArg (algebraMap (ZMod 5) F) (show (27 : ZMod 5) = 2 by decide)
    have nz : (144 : F) ≠ 0 := by
      simpa [map_ofNat] using
        (map_ne_zero_iff _ (algebraMap (ZMod 5) F).injective).mpr
          (show (144 : ZMod 5) ≠ 0 by decide)
    rw [z]
    apply isNode_of_singular <;>
      norm_num [W, Affine.equation_iff, Affine.nonsingular_iff', c₄, b₂, b₄, nz]
  · norm_num [E₁, W, Affine.nonsingular_iff', Affine.equation_iff]
  · norm_num [E₂, W, Affine.nonsingular_iff', Affine.equation_iff]
  · obtain ⟨π, eq⟩ :=
      IsAlgClosed.exists_pow_nat_eq (5 : AlgebraicClosure ℚ) (by decide : 0 < 3)
    let v : ℚ⟮π⟯ := AdjoinSimple.gen ℚ π
    exact ⟨π, eq, scaleCusp v (Subtype.ext eq)⟩


end WeierstrassCurve
