/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational parametrization of the projective circle

The homogeneous parameter includes the tangent line at $(-1:0:1)$.

## References

* J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/ectext6.pdf),
  BookSurge, 2006, Ch. I, §2, “Curves of degree two”, p. 19, last paragraph.
-/

open scoped LinearAlgebra.Projectivization

namespace Projectivization

private def coords (v : Fin 2 → ℚ) : Fin 3 → ℚ :=
  ![v 0 ^ 2 - v 1 ^ 2, 2 * v 0 * v 1, v 0 ^ 2 + v 1 ^ 2]

private lemma coords_ne_zero {v : Fin 2 → ℚ} (hv : v ≠ 0) : coords v ≠ 0 := by
  intro h
  have hz : v 0 ^ 2 + v 1 ^ 2 = 0 := congrFun h 2
  have h₀ : v 0 = 0 := by by_contra hn; nlinarith [sq_nonneg (v 1), sq_pos_of_ne_zero hn]
  have h₁ : v 1 = 0 := by simpa [h₀] using hz
  apply hv
  ext i
  fin_cases i <;> assumption

private def circleMap : ℙ ℚ (Fin 2 → ℚ) → ℙ ℚ (Fin 3 → ℚ) :=
  Projectivization.lift (fun v ↦ mk ℚ (coords v.1) (coords_ne_zero v.2)) (by
    intro u v c h
    apply (mk_eq_mk_iff' ..).mpr
    refine ⟨c ^ 2, ?_⟩
    rw [h]
    ext i
    fin_cases i <;> simp [coords] <;> ring)

private lemma circleMap_injective : Function.Injective circleMap := by
  intro P Q
  induction P with | h u hu =>
  induction Q with | h v hv =>
  intro h
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ..).mp h
  have h₀ : c * (v 0 ^ 2 - v 1 ^ 2) = u 0 ^ 2 - u 1 ^ 2 := congrFun hc 0
  have h₁ : c * (2 * v 0 * v 1) = 2 * u 0 * u 1 := congrFun hc 1
  have h₂ : c * (v 0 ^ 2 + v 1 ^ 2) = u 0 ^ 2 + u 1 ^ 2 := congrFun hc 2
  apply (mk_eq_mk_iff' ..).mpr
  by_cases ha : u 0 = 0
  · have hb : u 1 ≠ 0 := fun hb ↦ hu (by ext i; fin_cases i <;> simp [ha, hb])
    refine ⟨c * v 1 / u 1, ?_⟩
    ext i
    fin_cases i
    · change (c * v 1 / u 1) * v 0 = u 0
      field_simp
      linear_combination h₁ / 2
    · change (c * v 1 / u 1) * v 1 = u 1
      field_simp
      linear_combination (h₂ - h₀) / 2
  · refine ⟨c * v 0 / u 0, ?_⟩
    ext i
    fin_cases i
    · change (c * v 0 / u 0) * v 0 = u 0
      field_simp
      linear_combination (h₂ + h₀) / 2
    · change (c * v 0 / u 0) * v 1 = u 1
      field_simp
      linear_combination h₁ / 2

private lemma circle_eqn (P : ℙ ℚ (Fin 2 → ℚ)) :
    (circleMap P).rep 0 ^ 2 + (circleMap P).rep 1 ^ 2 = (circleMap P).rep 2 ^ 2 := by
  induction P with | h v hv =>
  obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep ℚ (coords v) (coords_ne_zero hv)
  simp only [circleMap, Projectivization.lift_mk]
  rw [← hc]
  simp [coords, Units.smul_def]
  ring

private lemma exists_circleMap {P : ℙ ℚ (Fin 3 → ℚ)}
    (hP : P.rep 0 ^ 2 + P.rep 1 ^ 2 = P.rep 2 ^ 2) : ∃ Q, circleMap Q = P := by
  let v := P.rep
  change v 0 ^ 2 + v 1 ^ 2 = v 2 ^ 2 at hP
  have hv := P.rep_ne_zero
  change v ≠ 0 at hv
  rw [← mk_rep P]
  by_cases h : v 0 + v 2 = 0
  · have hx : v 0 = -(v 2) := by linarith
    have hy : v 1 = 0 := by simpa [hx] using hP
    have hz : v 2 ≠ 0 := by
      intro hz
      apply hv
      ext i
      fin_cases i <;> simp [hy, hx, hz]
    refine ⟨mk ℚ ![0, 1] (by simp), (mk_eq_mk_iff' ..).mpr ⟨(v 2)⁻¹, ?_⟩⟩
    change (v 2)⁻¹ • v = coords ![0, 1]
    ext i
    fin_cases i <;> simp [coords, hy] <;> field_simp
    linarith
  · have hw : ![v 0 + v 2, v 1] ≠ 0 := fun hw ↦ h (congrFun hw 0)
    refine ⟨mk ℚ _ hw, (mk_eq_mk_iff' ..).mpr ⟨2 * (v 0 + v 2), ?_⟩⟩
    change (2 * (v 0 + v 2)) • v = coords ![v 0 + v 2, v 1]
    ext i
    fin_cases i <;> simp [coords] <;> nlinarith

/-- **Rational parametrization of the projective circle.** The map
$(a:b)\mapsto(a^2-b^2:2ab:a^2+b^2)$ is a bijection from $\mathbb P^1(\mathbb Q)$
onto the points $(X:Y:Z)$ of $\mathbb P^2(\mathbb Q)$ with $X^2+Y^2=Z^2$.
Source: Milne, *Elliptic Curves* (2006), Ch. I, §2, p. 19. -/
public noncomputable def rationalCircleEquiv : ℙ ℚ (Fin 2 → ℚ) ≃
    {P : ℙ ℚ (Fin 3 → ℚ) // P.rep 0 ^ 2 + P.rep 1 ^ 2 = P.rep 2 ^ 2} :=
  Equiv.ofBijective (fun Q ↦ ⟨circleMap Q, circle_eqn Q⟩) ⟨
    fun _ _ h ↦ circleMap_injective (congrArg Subtype.val h), by
      rintro ⟨P, hP⟩
      obtain ⟨Q, hQ⟩ := exists_circleMap hP
      exact ⟨Q, Subtype.ext hQ⟩⟩

public theorem rationalCircleEquiv_mk (v : Fin 2 → ℚ) (hv : v ≠ 0)
    (hw : ![v 0 ^ 2 - v 1 ^ 2, 2 * v 0 * v 1, v 0 ^ 2 + v 1 ^ 2] ≠ 0) :
    (rationalCircleEquiv (mk ℚ v hv)).1 =
      mk ℚ ![v 0 ^ 2 - v 1 ^ 2, 2 * v 0 * v 1, v 0 ^ 2 + v 1 ^ 2] hw := by rfl

end Projectivization
