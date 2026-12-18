/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Tactic

/-!
# Two torsion obstructions in Gamma-zero

## References

* J. S. Milne, *Modular Functions and Modular Forms*, version 1.31, §6.
-/

namespace CongruenceSubgroup
open Matrix
open scoped MatrixGroups
private lemma central_of_diag (g : SL(2, ℤ)) (hb : g 0 1 = 0) (hc : g 1 0 = 0) :
    g = 1 ∨ g = -1 := by
  have h := g.property; rw [det_fin_two] at h
  change g 0 0*g 1 1-g 0 1*g 1 0=1 at h; rw [hb,zero_mul,sub_zero] at h
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h with ⟨ha,hd⟩|⟨ha,hd⟩
  · left; apply SpecialLinearGroup.ext; intro i j; fin_cases i <;> fin_cases j <;> assumption
  · right; apply SpecialLinearGroup.ext; intro i j; fin_cases i <;> fin_cases j <;> assumption

private lemma off {g : SL(2, ℤ)} (h : g = 1 ∨ g = -1) : g 0 1 = 0 ∧ g 1 0 = 0 := by
  rcases h with rfl|rfl <;> decide

/-- **Projective torsion obstructions at levels divisible by four or nine.**
Let $N$ be a positive integer, and let $g\in\Gamma_0(N)$ be an integral determinant-one
matrix whose lower left entry is divisible by $N$. If $4\mid N$ and $g^2=\pm I$, then
$g=\pm I$. If $9\mid N$ and $g^3=\pm I$, then again $g=\pm I$. Thus the images in the
projective modular group have no elements of order two or three, respectively. The hypothesis
$0 < N$ follows the source's convention for the level; the proof does not use it.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), version 1.31 (2017), §6, p. 88, states these two exclusions for the projective image of $\Gamma_0(N)$. The congruence certificates used here are derived here. -/
public theorem gamma_zero_elliptic_order_obstructions (N : ℕ) (_hN : 0 < N)
    (g : SL(2, ℤ)) (hg : g ∈ Gamma0 N) :
    (4 ∣ N → (g ^ 2 = 1 ∨ g ^ 2 = -1) → g = 1 ∨ g = -1) ∧
    (9 ∣ N → (g ^ 3 = 1 ∨ g ^ 3 = -1) → g = 1 ∨ g = -1) := by
  have hd : g 0 0*g 1 1-g 0 1*g 1 0=1 := (det_fin_two _).symm.trans g.property
  change (g 1 0 : ZMod N)=0 at hg
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hg
  let t := g 0 0 + g 1 1
  have diag {k : ℕ} (hk : k ∣ N) : (g 0 0 : ZMod k)*(g 1 1 : ZMod k)=1 := by
    have hc : (g 1 0 : ZMod k)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
      (dvd_trans (by exact_mod_cast hk : (k:ℤ) ∣ (N:ℤ)) hdiv)
    have H := congrArg (Int.castRingHom (ZMod k)) hd
    simpa [hc] using H
  constructor
  · rintro hk h
    have ht : t ≠ 0 := by
      have test : ∀ a d : ZMod 4, a*d=1 → a+d≠0 := by decide
      intro e; apply test _ _ (diag hk); simpa [t] using congrArg (Int.castRingHom (ZMod 4)) e
    obtain ⟨hb,hc⟩ := off h
    change ((g.val)^2) 0 1=0 at hb; change ((g.val)^2) 1 0=0 at hc
    simp only [pow_two,Matrix.mul_apply,Fin.sum_univ_two] at hb hc
    apply central_of_diag <;> apply (mul_eq_zero.mp ?_).resolve_left ht
    · change (g 0 0+g 1 1)*g 0 1=0; linear_combination hb
    · change (g 0 0+g 1 1)*g 1 0=0; linear_combination hc
  · rintro hk h
    have ht : t^2-1 ≠ 0 := by
      have test : ∀ a d : ZMod 9, a*d=1 → (a+d)^2-1≠0 := by decide
      intro e; apply test _ _ (diag hk); simpa [t] using congrArg (Int.castRingHom (ZMod 9)) e
    obtain ⟨hb,hc⟩ := off h
    change ((g.val)^3) 0 1=0 at hb; change ((g.val)^3) 1 0=0 at hc
    simp only [pow_succ,pow_zero,one_mul,Matrix.mul_apply,Fin.sum_univ_two] at hb hc
    apply central_of_diag <;> apply (mul_eq_zero.mp ?_).resolve_left ht
    · change ((g 0 0+g 1 1)^2-1)*g 0 1=0; linear_combination hb+g 0 1*hd
    · change ((g 0 0+g 1 1)^2-1)*g 1 0=0; linear_combination hc+g 1 0*hd

end CongruenceSubgroup
