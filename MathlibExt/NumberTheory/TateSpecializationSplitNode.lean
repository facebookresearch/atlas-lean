/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.TateCurve
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.Tactic

/-!
# Specialization of the integral Tate model on a punctured p-adic disc

## References

* J. S. Milne, *Elliptic Curves*, second edition, the p-adic Tate subsection of Chapter III.
-/
namespace TateCurve
open PowerSeries WeierstrassCurve Filter
open scoped Topology PowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime]
private lemma linearTopology (p : ℕ) [Fact p.Prime] : IsLinearTopology ℤ_[p] ℤ_[p] := by
  let ball (r : { t : ℝ // 0 < t }) : Ideal ℤ_[p] :=
    { carrier := {x | ‖x‖ < r.val}
      zero_mem' := by simpa using r.prop
      add_mem' := fun {x y} hx hy => (PadicInt.nonarchimedean x y).trans_lt (max_lt hx hy)
      smul_mem' := fun a x hx => by
        change ‖a * x‖ < r.val; rw [norm_mul]
        exact
          ((mul_le_mul_of_nonneg_right (PadicInt.norm_le_one a) (norm_nonneg x)).trans_eq
                (one_mul _)).trans_lt
            hx }
  apply
    IsLinearTopology.mk_of_hasBasis ℤ_[p] (S := Ideal ℤ_[p]) (s := ball) (p := fun _ =>
      True)
  apply Metric.nhds_basis_ball.to_hasBasis
  · intro r hr; exact ⟨⟨r, hr⟩, trivial, by simp [ball, Metric.ball, dist_zero_right]⟩
  · intro r _; exact ⟨r.val, r.prop, by simp [ball, Metric.ball, dist_zero_right]⟩

private lemma canEval {q : ℤ_[p]} (hq : ‖q‖ < 1) : HasEval q :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq

local instance padicSeriesLinearTopology {p : ℕ} [Fact p.Prime] : IsLinearTopology ℤ_[p] ℤ_[p] :=
  linearTopology p

private noncomputable def evalAt (q : ℤ_[p]) (hq : ‖q‖ < 1) : PowerSeries ℤ →+* ℤ_[p] :=
  PowerSeries.eval₂Hom (φ := Int.castRingHom ℤ_[p]) continuous_of_discreteTopology
    (canEval hq)

private lemma evalAt_eq (q : ℤ_[p]) (hq : ‖q‖ < 1) :
    ⇑(evalAt q hq) = PowerSeries.eval₂ (Int.castRingHom ℤ_[p]) q :=
  PowerSeries.coe_eval₂Hom ..

private lemma evalX (q : ℤ_[p]) (hq : ‖q‖ < 1) : evalAt q hq X = q := by
  rw [evalAt_eq, eval₂_X]

private lemma evalC (q : ℤ_[p]) (hq : ‖q‖ < 1) (z : ℤ) : evalAt q hq (C z) = z := by
  rw [evalAt_eq, eval₂_C]; rfl

private lemma evalHasSum (q : ℤ_[p]) (hq : ‖q‖ < 1) (f : PowerSeries ℤ) :
    HasSum (fun n => ((coeff n f : ℤ) : ℤ_[p]) * q ^ n) (evalAt q hq f) := by
  rw [evalAt_eq]
  exact
    hasSum_eval₂ (φ := Int.castRingHom ℤ_[p]) continuous_of_discreteTopology (canEval hq)
      f

private lemma deltaTerms :
    constantCoeff tatePowerSeries.Δ = 0 ∧ coeff 1 tatePowerSeries.Δ = 1 := by
  have form :
    tatePowerSeries.Δ =
      -tateA6 + tateA4 ^ 2 - 64 * tateA4 ^ 3 - 432 * tateA6 ^ 2 +
        72 * (tateA4 * tateA6) :=
    by simp [tatePowerSeries, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]; ring
  have cc4 := constantCoeff_tateA4; have cc6 := constantCoeff_tateA6
  rw [form]; constructor
  · simp [cc4, cc6]
  · change
      coeff 1
          (-tateA6 + tateA4 ^ 2 - C 64 * tateA4 ^ 3 - C 432 * tateA6 ^ 2 +
            C 72 * (tateA4 * tateA6)) =
        1
    simp [pow_succ, coeff_one_mul, cc4, cc6, coeff_one_tateA6, coeff_one_tateA4]

private lemma cFour : constantCoeff tatePowerSeries.c₄ = 1 := by
  simp [tatePowerSeries, WeierstrassCurve.c₄, b₂, b₄, constantCoeff_tateA4]

private lemma factorDelta :
    ∃ U : (PowerSeries ℤ)ˣ, tatePowerSeries.Δ = X * U.val ∧ constantCoeff U.val = 1 := by
  obtain ⟨u, h⟩ := X_dvd_iff.mpr deltaTerms.1
  have c1 := deltaTerms.2
  rw [h, show 1 = 0 + 1 from rfl, coeff_succ_X_mul,
    coeff_zero_eq_constantCoeff_apply] at c1
  exact ⟨((isUnit_iff_constantCoeff).mpr (c1 ▸ isUnit_one)).unit, h, c1⟩

private lemma res (q : ℤ_[p]) (hq : ‖q‖ < 1) (f : PowerSeries ℤ) :
    PadicInt.toZMod (evalAt q hq f) = ((constantCoeff f : ℤ) : ZMod p) := by
  have not := PadicInt.not_isUnit_iff.mpr hq
  have z : PadicInt.toZMod q = 0 := by
    change q ∈ RingHom.ker PadicInt.toZMod
    rw [PadicInt.ker_toZMod]; exact not
  have e :=
    congrArg ((PadicInt.toZMod (p := p)).comp (evalAt q hq)) (sub_const_eq_X_mul_shift f)
  simpa [evalX, evalC, z] using
    sub_eq_zero.mp
      (show PadicInt.toZMod (evalAt q hq f) - ((constantCoeff f : ℤ) : ZMod p) = 0 by
        simpa [evalX, evalC, z] using e)

private lemma unitC4Minimal (W : WeierstrassCurve ℤ_[p]) (h : IsUnit W.c₄) (d : W.Δ ≠ 0)
    (C : VariableChange ℚ_[p]) (int : IsIntegral ℤ_[p] (C • W.baseChange ℚ_[p])) :
    (W.baseChange ℚ_[p]).Δ.valuation ≤ (C • W.baseChange ℚ_[p]).Δ.valuation := by
  let T := W.baseChange ℚ_[p]
  have nz : T.Δ ≠ 0 := by
    rw [show T.Δ = (W.Δ : ℚ_[p]) from WeierstrassCurve.map_Δ ..]
    exact PadicInt.coe_ne_zero.mpr d
  have c4 : T.c₄ = (W.c₄ : ℚ_[p]) := WeierstrassCurve.map_c₄ ..
  have cv : T.c₄.valuation = 0 := by
    rw [c4]
    have nv :=
      Padic.norm_eq_zpow_neg_valuation (p := p) (PadicInt.coe_ne_zero.mpr h.ne_zero)
    have nh : ‖(W.c₄ : ℚ_[p])‖ = 1 := PadicInt.isUnit_iff.mp h
    rw [nh] at nv
    have eq :=
      (zpow_right_injective₀
          (show (0 : ℝ) < p by exact_mod_cast (Fact.out (p := p.Prime)).pos)
          (show (p : ℝ) ≠ 1 by exact_mod_cast (Fact.out (p := p.Prime)).ne_one))
        (show (p : ℝ) ^ (-(W.c₄ : ℚ_[p]).valuation) = (p : ℝ) ^ (0 : ℤ) by
          simpa using nv.symm)
    omega
  let it := int
  let M := (C • T).integralModel ℤ_[p]
  have eqc : (M.c₄ : ℚ_[p]) = (C • T).c₄ := integralModel_c₄_eq ℤ_[p] (C • T)
  have ge := (Padic.norm_le_one_iff_val_nonneg (p := p) (M.c₄ : ℚ_[p])).mp M.c₄.prop
  rw [eqc, variableChange_c₄,
    Padic.valuation_mul (pow_ne_zero 4 (Units.ne_zero _))
      (c4 ▸ (PadicInt.coe_ne_zero.mpr h.ne_zero)),
    Padic.valuation_pow, cv] at ge
  change T.Δ.valuation ≤ (C • T).Δ.valuation
  rw [variableChange_Δ, Padic.valuation_mul (pow_ne_zero 12 (Units.ne_zero _)) nz,
    Padic.valuation_pow]
  omega

/--
**The Tate model specializes with a split node and minimal discriminant at every prime.**
For $q\in\mathbb Q_p$ with $0<|q|<1$, the discriminant has the same valuation
as the parameter. The reduced tangent lines are Y = 0 and Y = −X, also in characteristic two.

Source: J. S. Milne, [*Elliptic Curves*, second edition](https://www.jmilne.org/math/Books/EC2.pdf), Chapter III, pp. 102–103, equations (23)–(25) and the split-node characterization. The all-prime minimality and valuation certificates are derived here, the integrality of the Tate model being taken as known.
-/
public theorem tate_specialization_split_node_and_minimal_discriminant (p : ℕ)
    [Fact p.Prime] (q : ℤ_[p]) (hne : q ≠ 0) (hq : ‖q‖ < 1) :
    ∃ ev : PowerSeries ℤ →+* ℤ_[p],
      (∀ f, HasSum (fun n => ((PowerSeries.coeff n f : ℤ) : ℤ_[p]) * q ^ n) (ev f)) ∧
        let W := tatePowerSeries.map ev
        let E := W.baseChange ℚ_[p]
        IsUnit W.c₄ ∧
          E.Δ ≠ 0 ∧
            E.Δ.valuation = (q : ℚ_[p]).valuation ∧
              W.map PadicInt.toZMod = ⟨1, 0, 0, 0, 0⟩ ∧
                (∀ x y : ZMod p,
                    (W.map PadicInt.toZMod).toAffine.Equation x y ∧
                        ¬(W.map PadicInt.toZMod).toAffine.Nonsingular x y ↔
                      x = 0 ∧ y = 0) ∧
                  (∀ x y : ZMod p, y ^ 2 + x * y = 0 ↔ y = 0 ∨ y = -x) ∧
                    ∀ C : VariableChange ℚ_[p],
                      WeierstrassCurve.IsIntegral ℤ_[p] (C • E) →
                        E.Δ.valuation ≤ (C • E).Δ.valuation := by
  let ev := evalAt q hq; refine ⟨ev, evalHasSum q hq, ?_⟩
  let W := tatePowerSeries.map ev; let E := W.baseChange ℚ_[p]
  have c4 : IsUnit W.c₄ := by
    rw [show W.c₄ = ev tatePowerSeries.c₄ from WeierstrassCurve.map_c₄ ..]
    exact (isUnit_iff_constantCoeff.mpr (cFour ▸ isUnit_one)).map ev
  obtain ⟨u, du, _⟩ := factorDelta
  have d : W.Δ = q * ev u.val := by
    change (tatePowerSeries.map ev).Δ = _
    rw [WeierstrassCurve.map_Δ, du, map_mul, evalX]
  have unit := u.isUnit.map ev
  have nz : W.Δ ≠ 0 := d ▸ mul_ne_zero hne unit.ne_zero
  have de : E.Δ = (W.Δ : ℚ_[p]) := WeierstrassCurve.map_Δ ..
  have dv : E.Δ.valuation = (q : ℚ_[p]).valuation := by
    rw [de, d, PadicInt.coe_mul,
      Padic.valuation_mul (PadicInt.coe_ne_zero.mpr hne)
        (PadicInt.coe_ne_zero.mpr unit.ne_zero)]
    have nv :=
      Padic.norm_eq_zpow_neg_valuation (p := p) (PadicInt.coe_ne_zero.mpr unit.ne_zero)
    have nh : ‖(ev u.val : ℚ_[p])‖ = 1 := PadicInt.isUnit_iff.mp unit
    rw [nh] at nv
    have eq :=
      (zpow_right_injective₀
          (show (0 : ℝ) < p by exact_mod_cast (Fact.out (p := p.Prime)).pos)
          (show (p : ℝ) ≠ 1 by exact_mod_cast (Fact.out (p := p.Prime)).ne_one))
        (show (p : ℝ) ^ (-(ev u.val : ℚ_[p]).valuation) = (p : ℝ) ^ (0 : ℤ) by
          simpa using nv.symm)
    omega
  have fibre : W.map PadicInt.toZMod = ⟨1, 0, 0, 0, 0⟩ := by
    ext <;>
      simp [W, ev, WeierstrassCurve.map, res, constantCoeff_tateA4, constantCoeff_tateA6]
  refine ⟨c4, de ▸ PadicInt.coe_ne_zero.mpr nz, dv, fibre, ?_, ?_, unitC4Minimal W c4 nz⟩
  · intro x y; rw [fibre]; simp only [Affine.nonsingular_iff', Affine.equation_iff]; dsimp
    constructor
    · rintro ⟨eq, h⟩
      simp only [one_mul, zero_mul, mul_zero, add_zero, not_and, not_or, not_not] at eq h
      have dxy := h eq
      have dy : 2 * y + x = 0 := by linear_combination dxy.2
      have dx : y = 3 * x ^ 2 := by exact sub_eq_zero.mp dxy.1
      have a : x * (6 * x + 1) = 0 := by linear_combination dy - 2 * dx
      by_cases xn : x = 0
      · exact ⟨xn, by simpa [xn] using dx⟩
      · have z := (mul_eq_zero.mp a).resolve_left xn
        have eqn : x ^ 2 * (4 * x + 1) = 0 := by
          linear_combination (2 * y + x) * dy - 4 * eq
        have z2 := (mul_eq_zero.mp eqn).resolve_left (pow_ne_zero _ xn)
        exfalso; apply (one_ne_zero : (1 : ZMod p) ≠ 0); linear_combination 3 * z2 - 2 * z
    · rintro ⟨rfl, rfl⟩; simp
  · intro x y
    rw [show y ^ 2 + x * y = y * (y + x) by ring, mul_eq_zero, add_eq_zero_iff_eq_neg]


end TateCurve
