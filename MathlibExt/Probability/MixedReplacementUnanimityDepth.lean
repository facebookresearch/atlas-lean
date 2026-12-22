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
# Population calibration under uncertain replacement

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25. Vadhan draws independent samples. The comparison with
finite-population depletion and the exceptional balanced depth are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.MixedReplacementUnanimityDepth

/-- **Four unanimous-success readings with a hidden replacement rule.** The source
success fraction is $p$ in a population of size $N$. One arm draws independently and
the other, chosen with probability $t$, depletes one marked unit after each success.
Use populations of at least four in the urn interpretation, with $Np$ an integer.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25. Vadhan samples independent trials. The mixture with
sampling without replacement is defined here. -/
noncomputable def panel (N p t : ℝ) :=
  let a := p*(N*p-1)/(N-1); let b := a*(N*p-2)/(N-2)
  (p,(1-t)*p^2+t*a,(1-t)*p^3+t*b,(1-t)*p^4+t*b*(N*p-3)/(N-3))

/-- **Depletion size and mixing fraction are identifiable, even at balanced composition.**
Take population sizes greater than three, an interior marked fraction, and a positive
depletion weight. The first four all-success readings identify the size, fraction and
weight. Off balance three readings suffice. At balance, two different even sizes and
interior mixture weights agree on the first three but not the fourth. Integrality is not
needed for the algebraic inverse.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25. Vadhan uses independent repeated sampling. The
finite-population calibration and the sharp balanced obstruction are proved here. -/
theorem identify (N M p q t u : ℝ) (n : 3 < N) (m : 3 < M) (pp : 0 < p ∧ p < 1) (pt : 0 < t) :
    let P := panel N p t; let Q := panel M q u
    (P=Q ↔ N=M ∧ p=q ∧ t=u) ∧
      (p≠1/2 → P.1=Q.1 → P.2.1=Q.2.1 → P.2.2.1=Q.2.2.1 → N=M ∧ t=u) ∧
      (let a := panel 6 (1/2) (1/4); let b := panel 10 (1/2) (9/20)
       a.1=b.1 ∧ a.2.1=b.2.1 ∧ a.2.2.1=b.2.2.1 ∧ a.2.2.2≠b.2.2.2) := by
  intro P Q
  let d := fun N p t ↦ p^2-(panel N p t).2.1
  have two (K p u : ℝ) (hk : 3 < K) : d K p u*(K-1)=u*p*(1-p) := by
    dsimp [d,panel]; field_simp [show K-1≠0 by linarith]; ring
  have three (K p u : ℝ) (hk : 3 < K) :
      ((p^3-(panel K p u).2.2.1)-3*p*d K p u)*(K-2)=(4*p-2)*d K p u := by
    dsimp [d,panel]; field_simp [show K-1≠0 by linarith,show K-2≠0 by linarith]; ring
  have four (K u : ℝ) (hk : 3 < K) :
      (4*((1/2:ℝ)^4-(panel K (1/2) u).2.2.2)-6*d K (1/2) u)*(K-3)= -3*d K (1/2) u := by
    dsimp [d,panel]; field_simp [show K-1≠0 by linarith,show K-2≠0 by linarith,
      show K-3≠0 by linarith]; ring
  have nz : d N p t≠0 := by
    intro e; have a := two N p t n; rw [e,zero_mul] at a
    exact (mul_ne_zero (mul_ne_zero pt.ne' pp.1.ne') (sub_pos.mpr pp.2).ne') a.symm
  have rate (sz : N=M) (g : d N p t=d M p u) : t=u := by
    have a := two N p t n; have b := two M p u m; rw [← g,← sz] at b
    apply mul_right_cancel₀ (mul_ne_zero pp.1.ne' (sub_pos.mpr pp.2).ne'); linear_combination b-a
  have off (un : p≠1/2) (s2 : (panel N p t).2.1=(panel M p u).2.1)
      (s3 : (panel N p t).2.2.1=(panel M p u).2.2.1) : N=M := by
    have g : d N p t=d M p u := by dsimp [d]; rw [s2]
    have a := three N p t n; have b := three M p u m; rw [← g,← s3] at b
    have z : p^3-(panel N p t).2.2.1-3*p*d N p t≠0 := by
      intro e; rw [e,zero_mul] at a
      exact (mul_ne_zero (show 4*p-2≠0 by intro z; apply un; linarith) nz) a.symm
    apply mul_left_cancel₀ z; linear_combination a-b
  refine ⟨⟨?_,?_⟩,?_,by norm_num [panel]⟩
  · intro eq; have eqp : p=q := congrArg Prod.fst eq; subst q
    have s2 := congrArg (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.1) eq
    have g : d N p t=d M p u := by
      dsimp only [d]; rw [show (panel N p t).2.1=(panel M p u).2.1 from s2]
    have sz : N=M := by
      by_cases un : p=1/2
      · subst p; have a := four N t n; have b := four M u m
        have s4 : (panel N (1/2) t).2.2.2=(panel M (1/2) u).2.2.2 := congrArg (fun z ↦ z.2.2.2) eq
        rw [← s4,← g] at b
        have z : 4*((1/2:ℝ)^4-(panel N (1/2) t).2.2.2)-6*d N (1/2) t≠0 := by
          intro e; rw [e,zero_mul] at a; apply nz; linarith only [a]
        apply mul_left_cancel₀ z; linear_combination a-b
      · exact off un s2 (congrArg (fun z ↦ z.2.2.1) eq)
    exact ⟨sz,rfl,rate sz g⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl
  · intro un e s2 s3; change p=q at e; subst q; have sz := off un s2 s3
    exact ⟨sz,rate sz (by change p^2-P.2.1=p^2-Q.2.1; rw [s2])⟩

end MathlibExt.Probability.MixedReplacementUnanimityDepth
