/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.GroupTheory.Order.Min
import Mathlib.Tactic.LinearCombination

/-!
# Signed and positive cusp widths for the group Gamma one

At a cusp represented by the first column of an integral determinant-one matrix, conjugate
an integer translation back to the cusp. The positive lift gives three congruences. Their
signed counterparts can give a genuinely smaller period only at level four.

## References

* A. V. Sutherland, MIT 18.786, Spring 2024, Lecture 4, Definition 4.7 and §4.3, pp. 2–3,
  <https://math.mit.edu/classes/18.786/2024/LectureNotes4.pdf>.
-/

namespace CongruenceSubgroup

open Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups

private abbrev P (g : SL(2, ℤ)) (n : ℕ) := g * T ^ (n : ℤ) * g⁻¹
private lemma entries (g : SL(2, ℤ)) (n : ℕ) :
    (P g n).val = !![1-n*g 0 0*g 1 0,n*(g 0 0)^2; -n*(g 1 0)^2,1+n*g 0 0*g 1 0] := by
  have h := g.property; rw [det_fin_two] at h
  simp only [P,coe_mul,coe_T_zpow,coe_inv,adjugate_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_succ] <;>
    linarith only [h]
private lemma signed (N : ℕ) (g : SL(2, ℤ)) (n : ℕ) :
    let a : ZMod N := g 0 0; let c : ZMod N := g 1 0
    (P g n ∈ Gamma1 N ↔ n*a*c=0 ∧ n*c^2=0) ∧
    (-P g n ∈ Gamma1 N ↔ n*a*c=2 ∧ n*a*c= -2 ∧ n*c^2=0) := by
  intro a c
  have H (i j : Fin 2) := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℤ ↦ m i j) (entries g n)
  have h00 : (P g n) 0 0 = 1-n*g 0 0*g 1 0 := H 0 0
  have h11 : (P g n) 1 1 = 1+n*g 0 0*g 1 0 := H 1 1
  have h10 : (P g n) 1 0 = -n*(g 1 0)^2 := H 1 0
  simp only [Gamma1_mem,SpecialLinearGroup.coe_neg,Matrix.neg_apply,h00,h11,h10,
    Int.cast_mul,Int.cast_neg,Int.cast_sub,Int.cast_one,Int.cast_add,Int.cast_natCast,Int.cast_pow]
  dsimp [a,c]; constructor <;> constructor
  · rintro ⟨h,-,j⟩; exact ⟨by linear_combination -h,by linear_combination -j⟩
  · rintro ⟨h,j⟩; exact ⟨by linear_combination -h,by linear_combination h,by linear_combination -j⟩
  · rintro ⟨h,i,j⟩; exact ⟨by linear_combination h,by linear_combination -i,by linear_combination j⟩
  · rintro ⟨h,i,j⟩; exact ⟨by linear_combination h,by linear_combination -i,by linear_combination j⟩

/-- **Translation widths and the exceptional irregular cusps of Gamma one.**
At positive level $N$ take $g$ in the integral special linear group of degree two, with
first column $(a,c)$. It sends infinity to the cusp $a/c$. Let $P_n=gT^n g^{-1}$ for the
translation $T:z\mapsto z+1$ and nonnegative integer $n$. The positive lift belongs to
$\Gamma_1(N)$ exactly at multiples of $N/\gcd(N,|c|)$. A negative lift that is not already
a positive lift occurs exactly when $N=4$, $c=2$ modulo four and $n$ is odd: precisely
these cusps have projective width one instead of positive width two.

Source: A. V. Sutherland, MIT 18.786, Spring 2024, Lecture 4, Definition 4.7 and §4.3,
pp. 2–3, <https://math.mit.edu/classes/18.786/2024/LectureNotes4.pdf>.
The complete level and denominator classification is derived here. -/
public theorem gammaOne_signed_translation (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ)) (n : ℕ) :
    let c := g 1 0; let M := g * T^(n:ℤ) * g⁻¹
    (M ∈ Gamma1 N ↔ N / N.gcd c.natAbs ∣ n) ∧
    ((-M ∈ Gamma1 N ∧ M ∉ Gamma1 N) ↔ N=4 ∧ c%4=2 ∧ n%2=1) := by
  intro c M
  let a : ZMod N := g 0 0; let b : ZMod N := g 0 1
  let s : ZMod N := c; let d : ZMod N := g 1 1
  have hdet : a*d-b*s=1 := by
    have H := g.property; rw [det_fin_two] at H
    simpa [a,b,s,c,d] using congrArg (Int.castRingHom (ZMod N)) H
  have pos : M ∈ Gamma1 N ↔ (n:ZMod N)*s=0 := by
    rw [(signed N g n).1]; constructor
    · rintro ⟨h,j⟩; change (n:ZMod N)*a*s=0 at h; change (n:ZMod N)*s^2=0 at j
      linear_combination d*h-b*j-(n:ZMod N)*s*hdet
    · intro h; exact ⟨by change (n:ZMod N)*a*s=0; linear_combination a*h,
        by change (n:ZMod N)*s^2=0; linear_combination s*h⟩
  constructor
  · rw [pos,← nsmul_eq_mul,← addOrderOf_dvd_iff_nsmul_eq_zero]
    have he : addOrderOf s = addOrderOf (c.natAbs : ZMod N) := by
      change addOrderOf (c : ZMod N) = _
      cases c with
      | ofNat k => simp [Int.natAbs]
      | negSucc k => simp [Int.natAbs,-neg_add_rev]
    rw [he,ZMod.addOrderOf_coe _ hN.ne']
  · constructor
    · rintro ⟨hm,hn⟩; obtain ⟨hu,hv,hw⟩ := (signed N g n).2.mp hm
      have h4 : (4:ZMod N)=0 := by linear_combination hv-hu
      have hdv := (ZMod.natCast_eq_zero_iff 4 N).mp h4
      have hn4 : N=4 := by
        have H := Nat.le_of_dvd (by decide : 0<4) hdv
        interval_cases N <;> first
          | rfl
          | exact False.elim (hn ((signed _ g n).1.mpr ⟨hu.trans (by decide),hw⟩))
          | norm_num at hdv
      subst N
      have test : ∀ A B C D t : ZMod 4, A*D-B*C=1 → t*A*C=2 → t*C^2=0 →
          C.val=2 ∧ t.val%2=1 := by decide +kernel
      have res := test a b s d n hdet hu hw
      have hc := ZMod.val_intCast (n := 4) c; have hh := ZMod.val_natCast (n := 4) n
      change ((c : ZMod 4).val = 2 ∧ _ ) at res; omega
    · rintro ⟨rfl,hc,hn⟩
      have test : ∀ A B C D t : ZMod 4, A*D-B*C=1 → C.val=2 → t.val%2=1 →
          (t*A*C=2 ∧ t*A*C= -2 ∧ t*C^2=0) ∧ t*C ≠ 0 := by decide +kernel
      have hv := ZMod.val_intCast (n := 4) c; have hh := ZMod.val_natCast (n := 4) n
      have H := test a b s d n hdet (by change (c:ZMod 4).val=2; omega) (by omega)
      exact ⟨(signed _ g n).2.mpr H.1,fun h ↦ H.2 (pos.mp h)⟩

end CongruenceSubgroup
