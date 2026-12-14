/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# Isogeny degrees for rectangular complex tori

## References

* J. S. Milne, *Modular Functions and Modular Forms*, Example 1.6 and Proposition 3.3.
-/
namespace PeriodPair
open Matrix LinearMap
private abbrev V :=
  Fin 2 → ℤ

private noncomputable def periods (t : ℝ) : V →ₗ[ℤ] ℂ
    where
  toFun x := ⟨x 0, t * x 1⟩
  map_add' x y := by apply Complex.ext <;> simp; ring
  map_smul' n x := by apply Complex.ext <;> simp [zsmul_eq_mul]; ring

private noncomputable abbrev lat (t : ℝ) :=
  (periods t).range

private lemma coord (t : ℝ) (z : ℂ) : z ∈ lat t ↔ ∃ a b : ℤ, z = ⟨a, t * b⟩ := by
  constructor
  · rintro ⟨v, rfl⟩; exact ⟨v 0, v 1, rfl⟩
  · rintro ⟨a, b, rfl⟩; exact ⟨![a, b], rfl⟩

private lemma pinj (t : ℝ) (h : 0 < t) : Function.Injective (periods t) := by
  intro x y e; have a := congrArg Complex.re e; have b := congrArg Complex.im e
  change (x 0 : ℝ) = y 0 at a; change t * (x 1 : ℝ) = t * y 1 at b; ext i; fin_cases i
  · exact_mod_cast a
  · exact_mod_cast mul_left_cancel₀ h.ne' b

private abbrev good (t s : ℝ) (z : ℂ) :=
  ∀ x ∈ lat t, z * x ∈ lat s

private lemma classify {t s : ℝ} (_hs : 0 < s) (z : ℂ) :
    good t s z ↔
      ∃ a b c d : ℤ, z = ⟨a, s * b⟩ ∧ (c : ℝ) = -(s * t) * b ∧ (d : ℝ) * s = a * t := by
  constructor
  · intro h
    obtain ⟨a, b, ez⟩ :=
      (coord s _).mp (h 1 ((coord ..).mpr ⟨1, 0, by apply Complex.ext <;> simp⟩))
    rw [mul_one] at ez
    obtain ⟨c, d, e⟩ :=
      (coord s _).mp
        (h (⟨0, t⟩ : ℂ) ((coord ..).mpr ⟨0, 1, by apply Complex.ext <;> simp⟩))
    rw [ez] at e; have r := congrArg Complex.re e; have i := congrArg Complex.im e
    simp only [Complex.mul_re, Complex.mul_im, mul_zero, zero_sub, add_zero] at r i
    exact ⟨a, b, c, d, ez, by linarith [r], by linarith [i]⟩
  · rintro ⟨a, b, c, d, rfl, hc, hd⟩ x hx; obtain ⟨u, v, rfl⟩ := (coord t _).mp hx
    apply (coord s _).mpr; refine ⟨a * u + c * v, b * u + d * v, ?_⟩
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;>
      [linear_combination -(v : ℝ) * hc; linear_combination -(v : ℝ) * hd]

private lemma existsM {t s : ℝ} (_ht : 0 < t) (hs : 0 < s) :
    (∃ z : ℂ, z ≠ 0 ∧ good t s z) ↔
      (∃ q : ℚ, (q : ℝ) = t / s) ∨ ∃ q : ℚ, (q : ℝ) = t * s := by
  constructor
  · rintro ⟨z, hz, ok⟩; obtain ⟨a, b, c, d, rfl, hc, hd⟩ := (classify hs _).mp ok
    by_cases ha : a = 0
    · right; have hb : b ≠ 0 := fun h => hz (by simp [ha, h]; rfl)
      refine ⟨-(c : ℚ) / b, ?_⟩; push_cast
      apply (div_eq_iff (Int.cast_ne_zero.mpr hb)).mpr; linear_combination -hc
    · left; refine ⟨(d : ℚ) / a, ?_⟩; push_cast
      apply (div_eq_div_iff (Int.cast_ne_zero.mpr ha) hs.ne').mpr; linarith
  · rintro (⟨q, h⟩ | ⟨q, h⟩)
    · have eq : (q.num : ℝ) * s = q.den * t := by
        rw [Rat.cast_def] at h
        have e := (div_eq_div_iff (by positivity : (q.den : ℝ) ≠ 0) hs.ne').mp h; linarith
      refine
        ⟨⟨q.den, 0⟩, fun e => ?_,
          (classify hs _).mpr
            ⟨q.den, 0, 0, q.num, by apply Complex.ext <;> simp, by simp, by
              exact_mod_cast eq⟩⟩
      have e' := congrArg Complex.re e; change (q.den : ℝ) = 0 at e'
      exact (Nat.cast_ne_zero.mpr q.den_ne_zero) e'
    · have eq : (q.num : ℝ) = (t * s) * q.den := by
        rw [Rat.cast_def] at h
        exact (div_eq_iff (by positivity : (q.den : ℝ) ≠ 0)).mp h
      refine
        ⟨⟨0, s * q.den⟩, fun e => ?_,
          (classify hs _).mpr
            ⟨0, q.den, -q.num, 0, by apply Complex.ext <;> simp, by
              push_cast
              linear_combination -eq, by simp⟩⟩
      have e' := congrArg Complex.im e; change s * (q.den : ℝ) = 0 at e'
      exact (mul_ne_zero hs.ne' (Nat.cast_ne_zero.mpr q.den_ne_zero)) e'

private lemma degree {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (z : ℂ) (hz : z ≠ 0)
    (a b c d : ℤ) (ez : z = ⟨a, s * b⟩) (hc : (c : ℝ) = -(s * t) * b)
    (hd : (d : ℝ) * s = a * t) :
    ∃ f : (ℂ ⧸ lat t) →ₗ[ℤ] (ℂ ⧸ lat s),
      Function.Surjective f ∧
        (∀ x, f ((lat t).mkQ x) = (lat s).mkQ (z * x)) ∧
          (Nat.card f.ker : ℝ) = (t / s) * a ^ 2 + t * s * b ^ 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![a, c; b, d]; let m := M.mulVecLin
  let U := (LinearEquiv.smulOfNeZero ℂ ℂ z hz).restrictScalars ℤ
  have link (v : V) : U (periods t v) = periods s (m v) := by
    change z * (_ : ℂ) = _; rw [ez]; apply Complex.ext
    · simp only [Complex.mul_re]; change _ = ((M.mulVec v 0 : ℤ) : ℝ)
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, periods]
      linear_combination -(v 1 : ℝ) * hc
    · simp only [Complex.mul_im]; change _ = s * ((M.mulVec v 1 : ℤ) : ℝ)
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, periods]
      linear_combination -(v 1 : ℝ) * hd
  let f :=
    (lat t).mapQ (lat s) U.toLinearMap (by rintro x ⟨v, rfl⟩; exact ⟨m v, (link v).symm⟩)
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := (lat s).mkQ_surjective y
    exact
      ⟨(lat t).mkQ (U.symm x), by
        change (lat s).mkQ (U (U.symm x)) = _
        rw [U.apply_symm_apply]⟩
  let w := (lat t).mkQ.comp (U.symm.toLinearMap.comp (periods s))
  have we (v) : w v = (lat t).mkQ (U.symm (periods s v)) := rfl
  have ker : w.ker = m.range := by
    ext v; change (lat t).mkQ (U.symm (periods s v)) = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; constructor
    · rintro ⟨v', hv'⟩
      exact ⟨v', pinj s hs ((link v').symm.trans (U.eq_symm_apply.mp hv'))⟩
    · rintro ⟨v', rfl⟩; exact ⟨v', U.eq_symm_apply.mpr (link _)⟩
  have ran : w.range = f.ker := by
    ext y; constructor
    · rintro ⟨v, rfl⟩; change (lat s).mkQ (U (U.symm (periods s v))) = 0
      rw [U.apply_symm_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨v, rfl⟩
    · obtain ⟨v, rfl⟩ := (lat t).mkQ_surjective y; intro h
      change (lat s).mkQ (U v) = 0 at h
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h; obtain ⟨v', hv'⟩ := h
      exact ⟨v', congrArg (lat t).mkQ (U.symm_apply_eq.mpr hv')⟩
  have mi : Function.Injective m := fun v v' h =>
    pinj t ht
      (U.injective ((link v).trans ((congrArg (periods s) h).trans (link v').symm)))
  have det := Submodule.natAbs_det_equiv m.range (LinearEquiv.ofInjective m mi)
  change m.det.natAbs = Nat.card (V ⧸ m.range) at det
  have de : m.det = M.det := by
    change M.mulVecLin.det = M.det
    rw [← Matrix.toLin'_apply', LinearMap.det_toLin']
  have lin :=
    ((Submodule.quotEquivOfEq _ _ ker.symm).trans w.quotKerEquivRange).trans
      (LinearEquiv.ofEq _ _ ran)
  have val : ((a * d - c * b : ℤ) : ℝ) = (t / s) * a ^ 2 + t * s * b ^ 2 := by
    push_cast
    field_simp; linear_combination (a : ℝ) * hd - (s * b) * hc
  refine ⟨f, sur, fun x => rfl, ?_⟩
  rw [← Nat.card_congr lin.toEquiv, ← det, de, Matrix.det_fin_two]
  change (((a * d - c * b).natAbs : ℕ) : ℝ) = _
  have pos : 0 ≤ a * d - c * b := by
    exact_mod_cast (val.symm ▸ (by positivity : 0 ≤ (t / s) * a ^ 2 + t * s * b ^ 2))
  calc
    _ = ((a * d - c * b : ℤ) : ℝ) := by
      simpa only [Int.cast_natCast] using
        congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg pos)
    _ = _ := val

/-- **Isogenies between rectangular complex tori and their degrees.**
For $t,s>0$ and the tori $\mathbb C/(\mathbb Z+it\mathbb Z)$ and $\mathbb C/(\mathbb Z+is\mathbb
Z)$, there is a nonzero multiplier precisely when t/s or ts is rational. Every multiplier and the
cardinality of its kernel on the quotient tori are given by the two integer coordinates of its value
on one.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), v1.31, Example 1.6, p. 16 and Proposition 3.3 and Corollaries 3.4–3.6, pp. 42–43. Milne identifies origin-preserving holomorphic maps with multipliers. The rectangular-family criterion and degree formula are derived here.
-/
public theorem rectangular_complex_tori_isogeny_criterion_and_degrees (t s : ℝ)
    (ht : 0 < t) (hs : 0 < s) :
    ∃ (T S : Submodule ℤ ℂ),
      (∀ z : ℂ, z ∈ T ↔ ∃ a b : ℤ, z = ⟨a, t * b⟩) ∧
        (∀ z : ℂ, z ∈ S ↔ ∃ a b : ℤ, z = ⟨a, s * b⟩) ∧
          ((∃ z : ℂ, z ≠ 0 ∧ ∀ x ∈ T, z * x ∈ S) ↔
              (∃ q : ℚ, (q : ℝ) = t / s) ∨ ∃ q : ℚ, (q : ℝ) = t * s) ∧
            (∀ z : ℂ,
                (∀ x ∈ T, z * x ∈ S) ↔
                  ∃ a b c d : ℤ,
                    z = ⟨a, s * b⟩ ∧ (c : ℝ) = -(s * t) * b ∧ (d : ℝ) * s = a * t) ∧
              ∀ (z : ℂ) (_hz : z ≠ 0) (a b c d : ℤ),
                z = ⟨a, s * b⟩ →
                  (c : ℝ) = -(s * t) * b →
                    (d : ℝ) * s = a * t →
                      ∃ f : (ℂ ⧸ T) →ₗ[ℤ] (ℂ ⧸ S),
                        Function.Surjective f ∧
                          (∀ x, f (T.mkQ x) = S.mkQ (z * x)) ∧
                            (Nat.card f.ker : ℝ) = (t / s) * a ^ 2 + t * s * b ^ 2 :=
  ⟨lat t, lat s, coord t, coord s, existsM ht hs, classify hs, degree ht hs⟩


end PeriodPair
