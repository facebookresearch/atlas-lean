/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Conditional dissent under a tilted three-vote panel

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, majority amplification, pp. 22–23. Vadhan aggregates repeated decisions by majority. The
named dissenter channel, odds tilt and blind polarity calibration are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.DissenterTiltPolarityCalibration

/-- **Conditional signed report of a named dissenter.** For independent votes with
positive success odds $a,b,c$, the first is a positive dissenter with weight proportional
to $a$, or a negative dissenter with weight proportional to $bc$. Scale all odds by
$k$ before sampling and corrupt the reported sign with a channel of fidelity $g$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, majority amplification, pp. 22–23. Vadhan uses majority to aggregate decisions. The
tilted conditional dissenter readout is defined here. -/
noncomputable def report (g k a b c : ℝ) := g*((1-k*(b*c/a))/(1+k*(b*c/a)))

/-- **One extra tilted dissenter calibrates the three baseline conditional reports.**
All six candidate success odds are positive. Each sign reporter has a positive fidelity
(the probability model also requires fidelity at most one). The odds multiplier is
known and greater than one. Observe all three cyclic baseline reports and only the
first named report after tilting. Equality identifies each odds and the sign fidelity;
no condition on distances from a balanced dissenter report is imposed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, majority amplification, pp. 22–23. Vadhan studies majority-based error reduction.
Identification from the named discordance-conditioned observations is derived here. -/
theorem identify (a b c g A B C G k : ℝ) (pos : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < g)
    (alt : 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < G) (tilt : 1 < k) :
    (report g 1 a b c=report G 1 A B C ∧ report g 1 b c a=report G 1 B C A ∧
      report g 1 c a b=report G 1 C A B ∧ report g k a b c=report G k A B C) ↔
      a=A ∧ b=B ∧ c=C ∧ g=G := by
  obtain ⟨pa,pb,pc,pg⟩ := pos; obtain ⟨pA,pB,pC,pG⟩ := alt
  let f := fun (g z : ℝ) ↦ g*((1-z)/(1+z))
  have bound g z (pg : 0<g) (pz : 0<z) : |f g z|<g := by
    dsimp only [f]; rw [abs_mul,abs_of_pos pg]; apply (mul_lt_iff_lt_one_right pg).mpr
    rw [abs_div,abs_of_pos (by linarith : 0<1+z)]; apply (div_lt_one (by linarith)).mpr
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have curve g z (pz : 0<z) : (k-1)*(g^2-f g z*f g (k*z))=(1+k)*g*(f g z-f g (k*z)) := by
    have h : 0<k*z := mul_pos (by linarith) pz
    dsimp only [f]; field_simp [show 1+z≠0 by linarith,show 1+k*z≠0 by linarith]; ring
  constructor
  · rintro ⟨u,v,w,j⟩; let z := b*c/a; let Z := B*C/A
    have pz : 0<z := div_pos (mul_pos pb pc) pa; have pZ : 0<Z := div_pos (mul_pos pB pC) pA
    change f g (1*z)=f G (1*Z) at u; simp only [one_mul] at u
    change f g (k*z)=f G (k*Z) at j
    have h := curve g z pz; have H := curve G Z pZ; rw [← u,← j] at H
    have gain : g=G := by
      by_contra ne
      have poly : (k-1)*(g-G)*(g*G+f g z*f g (k*z))=0 := by linear_combination G*h-g*H
      have zero := (mul_eq_zero.mp poly).resolve_left
        (mul_ne_zero (sub_ne_zero.mpr tilt.ne') (sub_ne_zero.mpr ne))
      have bz := bound g z pg pz; have bZ := bound G (k*Z) pG (mul_pos (by linarith) pZ)
      rw [← j] at bZ; have prod := (mul_le_mul_of_nonneg_right bz.le (abs_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left bZ pg)
      rw [← abs_mul] at prod; have N := (abs_lt.mp prod).1; linarith only [zero,N]
    subst G
    have inv x y (xx : 0<x) (yy : 0<y) (e : f g x=f g y) : x=y := by
      have d := mul_left_cancel₀ pg.ne' e
      have l := (div_eq_div_iff (show 1+x≠0 by linarith) (show 1+y≠0 by linarith)).mp d
      linear_combination -l/2
    have ratio (a b c A B C : ℝ) (p : 0<a ∧ 0<b ∧ 0<c) (q : 0<A ∧ 0<B ∧ 0<C)
        (eq : report g 1 a b c=report g 1 A B C) : b*c*A=B*C*a := by
      simp only [report,one_mul] at eq
      exact (div_eq_div_iff p.1.ne' q.1.ne').mp (inv _ _ (div_pos (mul_pos p.2.1 p.2.2) p.1)
        (div_pos (mul_pos q.2.1 q.2.2) q.1) eq)
    have x := ratio a b c A B C ⟨pa,pb,pc⟩ ⟨pA,pB,pC⟩ (by simpa only [report,one_mul] using u)
    have y := ratio b c a B C A ⟨pb,pc,pa⟩ ⟨pB,pC,pA⟩ v
    have z := ratio c a b C A B ⟨pc,pa,pb⟩ ⟨pC,pA,pB⟩ w
    have recover (a b c A B C : ℝ) (pa : 0<a) (pA : 0<A) (nz : b*c*B*C≠0)
        (y : c*a*B=C*A*b) (z : a*b*C=A*B*c) : a=A := by
      apply (pow_left_inj₀ pa.le pA.le (by decide : 2≠0)).mp; apply mul_left_cancel₀ nz
      linear_combination a*b*C*y+C*A*b*z
    exact ⟨recover _ _ _ _ _ _ pa pA (by positivity) y z,
      recover _ _ _ _ _ _ pb pB (by positivity) z x,
      recover _ _ _ _ _ _ pc pC (by positivity) x y,rfl⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩; exact ⟨rfl,rfl,rfl,rfl⟩

end MathlibExt.Probability.DissenterTiltPolarityCalibration
