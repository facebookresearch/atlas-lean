/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
public import MathlibExt.AlgebraicGeometry.EllipticCurve.HasseInvariant
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
open WeierstrassCurve Polynomial
private instance censusThirteenPrime : Fact (Nat.Prime 13) := ⟨by decide⟩
private abbrev F := ZMod 13
private abbrev Model := F × F
private def W (m : Model) : WeierstrassCurve F := ⟨0, 0, 0, m.1, m.2⟩
private def smooth (m : Model) := 4 * m.1 ^ 3 + 27 * m.2 ^ 2 ≠ 0
private instance decSmooth (m : Model) : Decidable (smooth m) := by
  unfold smooth; infer_instance
private instance short (m : Model) : (W m).IsShortNF := ⟨rfl, rfl, rfl⟩
private lemma elliptic (m : Model) : (W m).IsElliptic ↔ smooth m := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, Δ_of_isShortNF]
  exact mul_ne_zero_iff.trans (and_iff_right (by decide))
private def T (m : Model) : ℤ := 13 - ((Finset.univ.filter fun xy : F × F =>
  xy.2 ^ 2 = xy.1 ^ 3 + m.1 * xy.1 + m.2).card : ℤ)
private lemma traceEq (m : Model) (h : smooth m) : (W m).toAffine.frobeniusTrace = T m := by
  classical
  have hm := (elliptic m).mpr h
  rw [Affine.frobeniusTrace_eq, Affine.natCard_point_eq_natCard_affineSolutions_add_one,
    Nat.card_zmod, Nat.card_eq_fintype_card]
  have eq : {xy : F × F // (W m).toAffine.Equation xy.1 xy.2} ≃
      {xy : F × F // xy.2 ^ 2 = xy.1 ^ 3 + m.1 * xy.1 + m.2} :=
    Equiv.subtypeEquivRight fun _ => by simp [Affine.equation_iff, W, pow_two]
  rw [Fintype.card_congr eq, Fintype.card_subtype]; unfold T; omega
private def hval (m : Model) := 7 * m.1 ^ 3 + 2 * m.2 ^ 2
private def scale (u : Fˣ) (m : Model) : Model := (u.val ^ 4 * m.1, u.val ^ 6 * m.2)
private lemma iso (m n : Model) : (∃ C : VariableChange F, C • W m = W n) ↔
    ∃ u : Fˣ, scale u m = n := by
  constructor
  · rintro ⟨C, h⟩
    have h1 := congrArg WeierstrassCurve.a₁ h
    have h2 := congrArg WeierstrassCurve.a₂ h
    have h3 := congrArg WeierstrassCurve.a₃ h
    have h4 := congrArg WeierstrassCurve.a₄ h
    have h6 := congrArg WeierstrassCurve.a₆ h
    simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, W, mul_zero, zero_add, sub_zero, add_zero] at h1 h2 h3 h4 h6
    have e : C.s = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left
        C.u⁻¹.ne_zero)).resolve_left (by decide)
    rw [e] at h2 h4
    have r : C.r = 0 := by
      rw [zero_pow (by decide), sub_zero] at h2; exact (mul_eq_zero.mp ((mul_eq_zero.mp
          h2).resolve_left (pow_ne_zero _ C.u⁻¹.ne_zero))).resolve_left (by decide)
    have t : C.t = 0 := by
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (pow_ne_zero _
          C.u⁻¹.ne_zero))).resolve_left (by decide)
    refine ⟨C.u⁻¹, Prod.ext ?_ ?_⟩
    · simpa only [scale, r, t, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, sub_zero] using h4
    · simpa only [scale, r, t, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
        zero_mul, add_zero, sub_zero] using h6
  · rintro ⟨u, rfl⟩; refine ⟨⟨u⁻¹, 0, 0, 0⟩, ?_⟩
    ext <;> simp [variableChange_def, W, scale]
private def modelCode (m : Model) := 13 * m.1.val + m.2.val
private def rep (m : Model) := (List.range 13).foldl (fun v u => if u = 0 then v else
  min v (modelCode (((u : F) ^ 4 * m.1), ((u : F) ^ 6 * m.2)))) (modelCode m)
private def baseModels := Finset.univ.filter smooth
private def counts : List ℕ := [2, 9, 8, 15, 6, 20, 12, 12, 12, 20, 6, 15, 8, 9, 2]
private lemma cert : baseModels.card = 156 ∧ (baseModels.image rep).card = 32 ∧
    (List.range 15).map (fun i => (baseModels.filter (fun m => T m = (i : ℤ) - 7)).card) = counts ∧
    ∀ m : Model, smooth m → ((T m : F) = hval m) ∧ -7 ≤ T m ∧ T m ≤ 7 := by decide +kernel
private lemma repTest (m n : Model) : rep m = rep n ↔ ∃ u : Fˣ, scale u m = n := by
  have code (v : F) (m : Model) (hv : v ≠ 0) : rep (v ^ 4 * m.1, v ^ 6 * m.2) = rep m := by
    exact (by decide +kernel : ∀ (z : F) (t : Model), z ≠ 0 → rep (z ^ 4 * t.1, z ^ 6 *
        t.2) = rep t) v m hv
  have has (t : Model) : ∃ u : Fˣ, rep t = modelCode (scale u t) := by
    exact (by decide +kernel : ∀ t : Model, ∃ u : Fˣ, rep t = modelCode (scale u t)) t
  constructor
  · intro h; obtain ⟨u, hu⟩ := has m; obtain ⟨v, hv⟩ := has n
    have inj : Function.Injective modelCode := by
      intro x y e; dsimp [modelCode] at e
      have a := ZMod.val_lt x.2; have b := ZMod.val_lt y.2
      exact Prod.ext ((ZMod.val_injective _ ) (by omega)) ((ZMod.val_injective _) (by omega))
    have eq := inj (hu.symm.trans (h.trans hv)); refine ⟨v⁻¹ * u, ?_⟩
    have a := congrArg Prod.fst eq; have b := congrArg Prod.snd eq
    dsimp [scale] at a b ⊢; ext <;> simp only [Units.val_inv_eq_inv_val, mul_pow]
    · rw [mul_assoc, a, ←mul_assoc, ←mul_pow, inv_mul_cancel₀ v.ne_zero, one_pow, one_mul]
    · rw [mul_assoc, b, ←mul_assoc, ←mul_pow, inv_mul_cancel₀ v.ne_zero, one_pow, one_mul]
  · rintro ⟨u, rfl⟩; exact (code _ _ u.ne_zero).symm
private lemma coeff (a b : F) : ((X ^ 3 + C a * X + C b) ^ 6).coeff 12 = 7 * a ^ 3 + 2 * b ^ 2 := by
  have eq : (X ^ 3 + C a * X + C b) ^ 6 =
      C (1 * a ^ 0 * b ^ 6) * X ^ 0 +
      C (6 * a ^ 1 * b ^ 5) * X ^ 1 +
      C (15 * a ^ 2 * b ^ 4) * X ^ 2 +
      C (20 * a ^ 3 * b ^ 3 + 6 * a ^ 0 * b ^ 5) * X ^ 3 +
      C (15 * a ^ 4 * b ^ 2 + 30 * a ^ 1 * b ^ 4) * X ^ 4 +
      C (6 * a ^ 5 * b ^ 1 + 60 * a ^ 2 * b ^ 3) * X ^ 5 +
      C (1 * a ^ 6 * b ^ 0 + 60 * a ^ 3 * b ^ 2 + 15 * a ^ 0 * b ^ 4) * X ^ 6 +
      C (30 * a ^ 4 * b ^ 1 + 60 * a ^ 1 * b ^ 3) * X ^ 7 +
      C (6 * a ^ 5 * b ^ 0 + 90 * a ^ 2 * b ^ 2) * X ^ 8 +
      C (60 * a ^ 3 * b ^ 1 + 20 * a ^ 0 * b ^ 3) * X ^ 9 +
      C (15 * a ^ 4 * b ^ 0 + 60 * a ^ 1 * b ^ 2) * X ^ 10 +
      C (60 * a ^ 2 * b ^ 1) * X ^ 11 +
      C (20 * a ^ 3 * b ^ 0 + 15 * a ^ 0 * b ^ 2) * X ^ 12 +
      C (30 * a ^ 1 * b ^ 1) * X ^ 13 +
      C (15 * a ^ 2 * b ^ 0) * X ^ 14 +
      C (6 * a ^ 0 * b ^ 1) * X ^ 15 +
      C (6 * a ^ 1 * b ^ 0) * X ^ 16 +
      C (1 * a ^ 0 * b ^ 0) * X ^ 18 := by
        simp only [map_add, map_mul, map_pow, C_ofNat, map_one]; ring
  rw [eq]; simp only [coeff_add, coeff_C_mul, coeff_X_pow]; norm_num; ring_nf
  exact (by decide : ∀ a b : F, a ^ 3 * 20 + b ^ 2 * 15 = a ^ 3 * 7 + b ^ 2 * 2) a b
private lemma hEq (m : Model) : (W m).hasseInvariant 13 = hval m := by
  have poly : (W m).twoTorsionPolynomial.toPoly = C (4 : F) * (X ^ 3 + C m.1 * X + C m.2) := by
    simp [WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly, W, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, C_ofNat]; ring
  rw [WeierstrassCurve.hasseInvariant, poly]; change ((C (4 : F) * _) ^ 6).coeff 12 = _
  rw [mul_pow, ←map_pow, coeff_C_mul, coeff, show (4 : F) ^ 6 = 1 by decide, one_mul]; rfl
private def exceptional : List (ℤ × Model) := [(-7, (0, 4)), (6, (2, 1)), (6, (4, 0)),
  (-6, (1, 0)), (-6, (7, 5)), (7, (0, 6))]
private def amb (m : Model) := hval m = 6 ∨ hval m = 7
private instance ambDec (m : Model) : Decidable (amb m) := by unfold amb; infer_instance
private lemma ambiguity (m : Model) (hm : smooth m) :
    (∃ n : Model, smooth n ∧ hval n = hval m ∧ T n ≠ T m) ↔ amb m := by
  constructor
  · rintro ⟨n, hn, hh, ht⟩; obtain ⟨em, lm, um⟩ := cert.2.2.2 m hm
    obtain ⟨en, ln, un⟩ := cert.2.2.2 n hn; rw [← em, ← en] at hh
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hh; obtain ⟨k, hk⟩ := hh
    change T m - T n = 13 * k at hk
    have cs : T m = -7 ∨ T m = 6 ∨ T m = -6 ∨ T m = 7 := by omega
    unfold amb; rw [← em]; rcases cs with a|a|a|a <;> rw [a] <;> decide
  · intro ha
    have two : ∀ v : Model, smooth v → amb v →
        ∃ n ∈ exceptional, hval n.2 = hval v ∧ n.1 ≠ T v := by decide +kernel
    obtain ⟨⟨t, n⟩, hn, he, hne⟩ := two m hm ha
    have check : ∀ e ∈ exceptional, smooth e.2 ∧ T e.2 = e.1 := by decide +kernel
    obtain ⟨h1, h2⟩ := check _ hn; exact ⟨n, h1, he, by simpa [h2] using hne⟩

/-- **Hasse-invariant collisions over the field of thirteen elements.**
There are 156 nonsingular short equations and 32 classes under changes of Weierstrass variables.
The invariant on $y^2=x^3+Ax+B$ is $7A^3+2B^2$. Only 6 and 7 occur with different integer traces.
For 6 the traces are −7 and 6, represented respectively by $(0,4)$ and $(2,1),(4,0)$.
For 7 they are −6 and 7, represented respectively by $(1,0),(7,5)$ and $(0,6)$.
In increasing trace order from −7 to 7, the model counts are
$2,9,8,15,6,20,12,12,12,20,6,15,8,9,2$.

Source: posed as an exercise in Andrew Sutherland, MIT 18.783 Elliptic Curves, Spring 2021,
Problem Set 4, Problem 1(a)–(d), p. 1,
<https://math.mit.edu/classes/18.783/2021/ProblemSet4.pdf#page=1>. The complete census and class
representatives are derived here. -/
public theorem hasse_invariant_thirteen_collision_census :
    letI publicThirteenPrime : Fact (Nat.Prime 13) := ⟨by decide⟩
    let W (m : ZMod 13 × ZMod 13) : WeierstrassCurve (ZMod 13) := ⟨0, 0, 0, m.1, m.2⟩
    let models := Finset.univ.filter (fun m : ZMod 13 × ZMod 13 => 4 * m.1 ^ 3 + 27 * m.2 ^ 2 ≠ 0)
    let t (m : ZMod 13 × ZMod 13) := (W m).toAffine.frobeniusTrace
    let iso (m n : ZMod 13 × ZMod 13) := ∃ C : VariableChange (ZMod 13), C • W m = W n
    let h (m : ZMod 13 × ZMod 13) := (W m).hasseInvariant 13
    let ex : List (ℤ × (ZMod 13 × ZMod 13)) := [(-7, (0, 4)), (6, (2, 1)), (6, (4, 0)),
        (-6, (1, 0)), (-6, (7, 5)), (7, (0, 6))]
    models.card = 156 ∧ (∃ c : (ZMod 13 × ZMod 13) → ℕ, (models.image c).card = 32 ∧ ∀ m n,
        c m = c n ↔ iso m n) ∧
      (List.range 15).map (fun i => (by classical exact (models.filter fun m => t m = (i :
          ℤ) - 7).card : ℕ)) =
        [2, 9, 8, 15, 6, 20, 12, 12, 12, 20, 6, 15, 8, 9, 2] ∧
      ∀ m ∈ models, (W m).IsElliptic ∧ h m = 7 * m.1 ^ 3 + 2 * m.2 ^ 2 ∧ (t m : ZMod 13) = h m ∧
        ((∃ n ∈ models, h n = h m ∧ t n ≠ t m) ↔ h m = 6 ∨ h m = 7) ∧
        (h m = 6 ∨ h m = 7 → ∃ v ∈ ex, t m = v.1 ∧ iso m v.2) := by
  classical
  refine ⟨cert.1, ⟨rep, cert.2.1, fun m n => (repTest m n).trans (iso m n).symm⟩, ?_, ?_⟩
  · change (List.range 15).map (fun i => (baseModels.filter (fun m => (W
      m).toAffine.frobeniusTrace = (i : ℤ) - 7)).card) = _
    change _ = counts
    rw [← show (List.range 15).map (fun i => (baseModels.filter (fun m => T m = (i : ℤ) -
        7)).card) = counts from cert.2.2.1]
    apply List.map_congr_left; intro i _; congr 1; ext m; simp only [Finset.mem_filter]
    exact and_congr_right fun hm => by rw [traceEq m ((Finset.mem_filter.mp hm).2)]
  · intro m hm; have good : smooth m := (Finset.mem_filter.mp hm).2
    change (W m).IsElliptic ∧ (W m).hasseInvariant 13 = hval m ∧ ((W
        m).toAffine.frobeniusTrace : F) = (W m).hasseInvariant 13 ∧
      ((∃ n ∈ baseModels, (W n).hasseInvariant 13 = (W m).hasseInvariant 13 ∧ (W
          n).toAffine.frobeniusTrace ≠ (W m).toAffine.frobeniusTrace) ↔ (W m).hasseInvariant 13
          = 6 ∨ (W m).hasseInvariant 13 = 7) ∧ _
    refine ⟨(elliptic m).mpr good, hEq m, ?_, ?_, ?_⟩
    · rw [traceEq m good, hEq]; exact (cert.2.2.2 _ good).1
    · simp_rw [hEq]; rw [traceEq m good]; change _ ↔ amb m; rw [← ambiguity m good]
      apply exists_congr; intro n; have em : n ∈ baseModels ↔ smooth n := by simp [baseModels]
      rw [em]; exact and_congr_right fun hn => by rw [traceEq n hn]
    · change ( (W m).hasseInvariant 13 = 6 ∨ (W m).hasseInvariant 13 = 7) → ∃ v ∈
        exceptional, (W m).toAffine.frobeniusTrace = v.1 ∧ ∃ C : VariableChange F, C • W m = W
        v.2
      rw [hEq]; intro ha
      have chk : ∀ m : Model, smooth m → amb m →
          ∃ v ∈ exceptional, T m = v.1 ∧ rep m = rep v.2 := by
        decide +kernel
      obtain ⟨v, hv, he, hr⟩ := chk m good ha
      exact ⟨v, hv, (traceEq m good).trans he, (iso ..).mpr ((repTest ..).mp hr)⟩
end MetaMathlibExt
