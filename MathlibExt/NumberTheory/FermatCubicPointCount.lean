/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Gauss's point count on the Fermat cubic

When cubing permutes the field, the first two homogeneous coordinates determine the third.
This identifies the projective Fermat cubic with a projective line on rational points.

## References

* J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/ectext6.pdf),
  BookSurge, 2006, Ch. IV, §9, “A brief history of zeta”, “Gauss 1801”, p. 157.
-/

open scoped LinearAlgebra.Projectivization

namespace Projectivization

variable {K : Type*} [Field K]

private def cubic (v : Fin 3 → K) : K := v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3

private lemma cubic_mk {v : Fin 3 → K} (hv : v ≠ 0) :
    cubic (mk K v hv).rep = 0 ↔ cubic v = 0 := by
  obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep K v hv
  rw [← hc]
  simp [cubic, Units.smul_def, mul_pow, ← mul_add]

private noncomputable def complete (e : K ≃ K) (v : Fin 2 → K) : Fin 3 → K :=
  ![v 0, v 1, e.symm (-(v 0 ^ 3 + v 1 ^ 3))]

private lemma complete_ne_zero (e : K ≃ K) {v : Fin 2 → K} (hv : v ≠ 0) : complete e v ≠ 0 := by
  intro h
  apply hv
  ext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1

private noncomputable def completeMap (e : K ≃ K) (he : ∀ a, e a = a ^ 3) :
    ℙ K (Fin 2 → K) → ℙ K (Fin 3 → K) :=
  Projectivization.lift (fun v ↦ mk K (complete e v.1) (complete_ne_zero e v.2)) (by
    intro u v c h
    apply (mk_eq_mk_iff' ..).mpr
    refine ⟨c, ?_⟩
    rw [h]
    ext i
    fin_cases i
    · rfl
    · rfl
    · apply e.injective
      change e (c * e.symm _) = e (e.symm _)
      rw [he, mul_pow, ← he (e.symm _), e.apply_symm_apply, e.apply_symm_apply]
      simp; ring)

private lemma card_cubic (e : K ≃ K) (he : ∀ a, e a = a ^ 3) :
    Nat.card {P : ℙ K (Fin 3 → K) // cubic P.rep = 0} = Nat.card (ℙ K (Fin 2 → K)) := by
  have hmem (P : ℙ K (Fin 2 → K)) : cubic (completeMap e he P).rep = 0 := by
    induction P with | h v hv =>
    apply (cubic_mk _).mpr
    change v 0 ^ 3 + v 1 ^ 3 + (e.symm _) ^ 3 = 0
    rw [← he (e.symm _), e.apply_symm_apply]; ring
  let f (P : ℙ K (Fin 2 → K)) : {P : ℙ K (Fin 3 → K) // cubic P.rep = 0} :=
    ⟨completeMap e he P, hmem P⟩
  apply Eq.symm
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · intro P Q
    induction P with | h u hu =>
    induction Q with | h v hv =>
    intro h
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ..).mp (congrArg Subtype.val h)
    apply (mk_eq_mk_iff' ..).mpr
    refine ⟨c, ?_⟩
    ext i
    fin_cases i
    · exact congrFun hc 0
    · exact congrFun hc 1
  · rintro ⟨P, hP⟩
    let v := P.rep
    have hxy : ![v 0, v 1] ≠ 0 := by
      intro h
      have h₀ : v 0 = 0 := congrFun h 0
      have h₁ : v 1 = 0 := congrFun h 1
      change v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3 = 0 at hP
      have h₂ : v 2 = 0 := by simpa [h₀, h₁] using hP
      apply P.rep_ne_zero
      change v = 0
      ext i; fin_cases i <;> assumption
    refine ⟨mk K _ hxy, Subtype.ext ?_⟩
    have hv : complete e ![v 0, v 1] = v := by
      ext i
      fin_cases i
      · rfl
      · rfl
      · apply e.injective
        change e (e.symm _) = e (v 2)
        rw [e.apply_symm_apply, he]
        exact neg_eq_of_add_eq_zero_right hP
    change mk K (complete e _) _ = P
    refine Eq.trans ((mk_eq_mk_iff' ..).mpr ⟨1, ?_⟩) P.mk_rep
    simpa using hv.symm

/-- **Gauss's point count on the Fermat cubic.** If $p$ is a prime congruent to $2$ modulo $3$,
then the projective cubic $X^3+Y^3+Z^3=0$ over $\mathbb F_p$ has exactly $p+1$ rational points.
Source: Milne, *Elliptic Curves* (2006), Ch. IV, §9, “Gauss 1801”, p. 157. -/
public theorem natCard_fermatCubic (p : ℕ) [Fact p.Prime] (hp : p % 3 = 2) :
    Nat.card {P : ℙ (ZMod p) (Fin 3 → ZMod p) //
      P.rep 0 ^ 3 + P.rep 1 ^ 3 + P.rep 2 ^ 3 = 0} = p + 1 := by
  have h : (Nat.card (ZMod p)ˣ).Coprime 3 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units, Nat.coprime_comm,
      Nat.prime_three.coprime_iff_not_dvd]
    omega
  have hinj : Function.Injective (fun x : ZMod p ↦ x ^ 3) := by
    intro x y hxy
    by_cases hx : x = 0
    · exact hx.trans (by simpa [hx] using hxy.symm : y = 0).symm
    by_cases hy : y = 0
    · simpa [hy] using hxy
    exact congrArg Units.val (h.pow_left_bijective.1 (show (Units.mk0 x hx) ^ 3 =
      (Units.mk0 y hy) ^ 3 from Units.ext hxy))
  let e := Equiv.ofBijective _ ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  change Nat.card {P : ℙ (ZMod p) (Fin 3 → ZMod p) // cubic P.rep = 0} = _
  rw [card_cubic e (fun _ ↦ rfl), card_of_finrank_two _ _ (by simp)]
  simp

end Projectivization
