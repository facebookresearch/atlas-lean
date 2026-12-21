/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Uncalibrated derivative energy at evaluation sites

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan builds codes by polynomial evaluation over finite fields.
The real squared level and slope measurements are introduced here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.PrivateSlopeEnergyQuadraticTwin
open Polynomial

/-- **A meter that combines squared level and squared intrinsic slope.** At a
real address, read the square of the symbol plus a private multiple of the
square of its derivative. The two summands are not separately reported.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan represents a codeword by polynomial evaluations. The real
energy readout with an uncalibrated slope coefficient is defined here. -/
noncomputable def energy (p : ℝ[X]) (u : ℝ) (x : ℝ) := (p.eval x)^2+u*(p.derivative.eval x)^2

private noncomputable def word (p : ℝ[X]) (u : ℝ) := p^2+C u*p.derivative^2

private theorem top (p : ℝ[X]) (n : ℕ) (deg : p.natDegree = n + 1) (u : ℝ) :
    (word p u).coeff (2*(n+1))=p.leadingCoeff^2 := by
  have deriv : p.derivative.natDegree=n := by simp [natDegree_derivative,deg]
  have z : (C u*p.derivative^2).natDegree<2*(n+1) := by
    have h := natDegree_C_mul_le u (p.derivative^2)
    have t : (p.derivative^2).natDegree≤2*n := deriv ▸ natDegree_pow_le
    omega
  rw [word,coeff_add,coeff_eq_zero_of_natDegree_lt z,add_zero,pow_two,
    show 2*(n+1)=p.natDegree+p.natDegree by omega,coeff_mul_degree_add_degree]; ring

/-- **Two gain settings pin a high-degree word; a quadratic can reflect its vertex height.**
Take two real words of the same known degree at least three, more than twice
that degree in distinct sampled addresses, and two different reference slope
coefficients. The rival gains are unrestricted. Matching both meters fixes the
two gains and fixes the word up to sign. For degree two, write the leading
coefficient as $a$ and the vertex height as $v$. Within the common oriented
curvature and vertex coordinate, the only alternatives are to keep the height
and gains, or to negate the height and shift both gains by $v/a$. This second
choice preserves the full curves, not just the sampled values.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan evaluates polynomial codewords over finite fields. The
real slope-energy inverse and the exception at quadratic degree are proved here. -/
theorem classify (p q : ℝ[X]) (n : ℕ) (S : Finset ℝ) (u v U V : ℝ)
    (dp : p.natDegree = n + 3) (dq : q.natDegree = n + 3) (many : 2 * (n + 3) < S.card) (sep :
        u ≠ v) :
    ((∀ x∈S,energy p u x=energy q U x ∧ energy p v x=energy q V x) ↔
      u=U ∧ v=V ∧ (p=q ∨ p= -q)) ∧ ∀ a h b B : ℝ,a≠0 →
      (let z := fun b ↦ C a*(X-C h)^2+C b
       (∀ x,energy (z b) u x=energy (z B) U x ∧ energy (z b) v x=energy (z B) V x) ↔
         (b=B ∧ u=U ∧ v=V) ∨ (B= -b ∧ U=u+b/a ∧ V=v+b/a)) := by
  classical
  have pd : p.derivative.natDegree=n+2 := by simp [natDegree_derivative,dp]
  have qd : q.derivative.natDegree=n+2 := by simp [natDegree_derivative,dq]
  have dlive : p.derivative≠0 := by intro e; rw [e,natDegree_zero] at pd; omega
  have qlive : q.derivative≠0 := by intro e; rw [e,natDegree_zero] at qd; omega
  have coeff (f : ℝ[X]) (g : ℝ) (degree : f.natDegree=n+3) : (word f g).natDegree≤2*(n+3) := by
    apply (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact degree ▸ natDegree_pow_le
    · have h := natDegree_C_mul_le g (f.derivative^2)
      have z : (f.derivative^2).natDegree≤2*f.derivative.natDegree := natDegree_pow_le
      rw [natDegree_derivative,degree] at z; omega
  constructor
  · refine ⟨?_,?_⟩
    · intro hit; have extend a b (obs : ∀ x∈S,energy p a x=energy q b x) : word p a=word q b := by
        apply eq_of_natDegree_lt_card_of_eval_eq' _ _ S _ ((max_le (coeff _ _ dp) (coeff _ _
            dq)).trans_lt many)
        intro x hx; simpa [word,energy] using obs x hx
      have l := extend u U (fun x hx ↦ (hit x hx).1); have r := extend v V (fun x hx ↦ (hit x hx).2)
      have e := congrArg (fun f : ℝ[X] ↦ f.coeff (2*(n+3))) l
      rw [top _ (n+2) dp,top _ (n+2) dq] at e
      have d2 : C (u-v)*p.derivative^2=C (U-V)*q.derivative^2 := by
        dsimp only [word] at l r
        rw [map_sub,map_sub]
        linear_combination l-r
      have ld : p.derivative.leadingCoeff^2=q.derivative.leadingCoeff^2 := by
        simp only [leadingCoeff_derivative,dp,dq,mul_pow]; rw [e]
      have h := congrArg (fun f : ℝ[X] ↦ f.coeff ((n+2)+(n+2))) d2
      have cp (f : ℝ[X]) (deg : f.natDegree=n+2) : (f^2).coeff ((n+2)+(n+2))=f.leadingCoeff^2 := by
        rw [←deg,pow_two,coeff_mul_degree_add_degree,pow_two]
      simp only [coeff_C_mul,cp _ pd,cp _ qd,←ld] at h
      have delta := mul_right_cancel₀ (pow_ne_zero 2 (leadingCoeff_ne_zero.mpr dlive)) h
      rw [←delta] at d2; have square := mul_left_cancel₀ (C_ne_zero.mpr (sub_ne_zero.mpr sep)) d2
      have sign := sq_eq_sq_iff_eq_or_eq_neg.mp square
      let Q : ℝ[X] := if p.derivative=q.derivative then q else -q
      have der : (Q-p).derivative=0 := by
        dsimp only [Q]; split_ifs with h
        · simp only [map_sub,h,sub_self]
        · simp only [map_sub,map_neg]; have z := sign.resolve_left h; rw [z,sub_self]
      obtain ⟨c,eq⟩ : ∃ c : ℝ,Q-p=C c := ⟨_,eq_C_of_derivative_eq_zero der⟩
      have alt : Q=p+C c := by linear_combination eq
      have Qsq : Q^2=q^2 := by dsimp only [Q]; split_ifs <;> ring
      have small : C (u-U)*p.derivative^2=C (2*c)*p+C (c^2) := by
        dsimp only [word] at l
        rw [←square,←Qsq,alt] at l
        rw [map_sub]
        simp only [map_mul,map_pow,map_ofNat]
        linear_combination l
      have gain : u=U := by
        by_contra ne; have lhs := congrArg natDegree small
        rw [natDegree_C_mul (sub_ne_zero.mpr ne),natDegree_pow,pd] at lhs
        have z := natDegree_add_le (C (2*c)*p) (C (c^2)); have y := natDegree_C_mul_le (2*c) p
        rw [natDegree_C] at z; omega
      have other : v=V := by linarith only [gain,delta]
      dsimp only [word] at l
      rw [gain,←square] at l
      exact ⟨gain,other,sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel l)⟩
    · rintro ⟨rfl,rfl,eq|eq⟩ x _ <;> simp [energy,eq]
  · intro a h b B nz z
    have eval (k t x : ℝ) : energy (z k) t x=(a*(x-h)^2+k)^2+t*(2*a*(x-h))^2 := by
      simp [energy,z,derivative_mul,derivative_pow]
      ring_nf
      simp
    simp_rw [eval]; constructor
    · intro hits; have c := (hits h).1; norm_num at c
      have l := (hits (h+1)).1; have r := (hits (h+1)).2
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp c with eq|eq
      · left; subst B
        have nonzero := (sq_pos_of_ne_zero (mul_ne_zero (by norm_num : (2:ℝ)≠0) nz)).ne'
        refine ⟨rfl,?_,?_⟩ <;> apply mul_right_cancel₀ nonzero
        · linear_combination l
        · linear_combination r
      · right; have opp : B= -b := by linarith
        refine ⟨opp,?_,?_⟩ <;> field_simp [nz]
        · apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:ℝ)≠0) nz)
          rw [opp] at l
          linear_combination -l
        · apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:ℝ)≠0) nz)
          rw [opp] at r
          linear_combination -r
    · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) x
      · exact ⟨rfl,rfl⟩
      · constructor <;> field_simp [nz] <;> ring

end MathlibExt.InformationTheory.PrivateSlopeEnergyQuadraticTwin
