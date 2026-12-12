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
# Mirror-pair census from noisy distance probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan measures the fraction of differing coordinates. The paired
probes and their noisy distance-moment reconstruction are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.MirrorProbeNoiseCensus

/-- **First and second centered moments of a noisy mirror-probe distance.** The
three counts are the numbers of zero-zero, one-one and mixed pairs. Each pair draws
a common probe bit with one-probability $u$, independently across pairs. Each mismatch
bit is then flipped independently with reliability $r=1-2e$ for flip rate $e$. The
first component is the mean mismatch count and the second its variance, each in count
units rather than relative distance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines distance by the fraction of disagreeing sites. This
paired measurement and its count moments are formulated here. -/
noncomputable def moments (a b c : ℕ) (r u : ℝ) : ℝ × ℝ :=
  let n : ℝ := a+b+c
  (n+(2*u-1)*r*((a:ℝ)-b),n*(1-r^2)/2+4*u*(1-u)*r^2*((a:ℝ)+b))

/-- **Two variance settings and a biased mean recover the entire paired census.** The
total number of mirror pairs is known, equal in both models, and nonzero. For both
models the bit reliability is positive. Take the variance at a fair probe, and both
moments at one known bias different from one half. Equal data force equality of the
reliability and all three integer counts. This still holds when the two equal-pair
counts coincide or every pair is mixed. Algebraically the conclusion also holds for
positive reliabilities greater than one and general real probe parameters off one half.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan considers coordinate discrepancies. The census and noise
identification under paired biased probes are proved here. -/
theorem identify (a b c A B C : ℕ) (r s u : ℝ) (size : a + b + c = A + B + C)
    (live : 0 < a + b + c) (pr : 0 < r) (ps : 0 < s) (off : u ≠ 1 / 2) :
    ((moments a b c r (1/2)).2=(moments A B C s (1/2)).2 ∧ moments a b c r u=moments A B C s u) ↔
      r=s ∧ a=A ∧ b=B ∧ c=C := by
  constructor
  · rintro ⟨fair,bias⟩; have avg := congrArg Prod.fst bias; have var := congrArg Prod.snd bias
    let n : ℝ := (a:ℝ)+b+c
    have N : (A:ℝ)+B+C=n := by dsimp [n]; exact_mod_cast size.symm
    have positive : 0<n := by dsimp [n]; exact_mod_cast live
    let X := r^2*((a:ℝ)+b); let Y := s^2*((A:ℝ)+B)
    let F := n*(1-r^2)/2; let G := n*(1-s^2)/2
    have H : F+X=G+Y := by
      dsimp [moments] at fair; rw [N] at fair; dsimp [F,G,X,Y,n] at *; linarith only [fair]
    have K : F+4*u*(1-u)*X=G+4*u*(1-u)*Y := by
      dsimp only [moments] at var; rw [N] at var; dsimp only [F,G,X,Y,n] at *
      linear_combination var
    have nz : 4*u*(1-u)-1≠0 := by intro e; apply off; nlinarith only [e,sq_nonneg (2*u-1)]
    have xy : X=Y := by apply mul_left_cancel₀ nz; linear_combination K-H
    have fg : F=G := by rw [xy] at H; linarith only [H]
    have sq : r^2=s^2 := by
      apply mul_left_cancel₀ positive.ne'; dsimp only [F,G] at fg; linear_combination -2*fg
    have rs : r=s := (pow_left_inj₀ pr.le ps.le (by decide : 2≠0)).mp sq
    subst s; have sum : (a:ℝ)+b=(A:ℝ)+B := mul_left_cancel₀ (pow_ne_zero 2 pr.ne') xy
    dsimp only [moments] at avg; rw [N] at avg
    have diff : (a:ℝ)-b=(A:ℝ)-B := by
      apply mul_left_cancel₀ (mul_ne_zero (by intro h; apply off; linarith : 2*u-1≠0) pr.ne')
      dsimp only [n] at avg; linear_combination avg
    have aa : a=A := by exact_mod_cast (show (a:ℝ)=A by linarith only [sum,diff])
    have bb : b=B := by exact_mod_cast (show (b:ℝ)=B by linarith only [sum,diff])
    exact ⟨rfl,aa,bb,by omega⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩; exact ⟨rfl,rfl⟩

end MathlibExt.InformationTheory.MirrorProbeNoiseCensus
