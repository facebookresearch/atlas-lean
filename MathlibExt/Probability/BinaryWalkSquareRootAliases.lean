/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# One-step aliases from binary walk squares

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition matrix, pp. 35–36; §4.3, graph squaring and Lemma 4.30, p. 106. Vadhan
squares a walk to alter its spectral expansion. Here the inverse problem is solved for general
two-state stochastic rows, without assuming symmetry or regularity.
-/

@[expose] public section
namespace MathlibExt.Probability.BinaryWalkSquareRootAliases

/-- **Update the mass of state one.** Let $a$ be the probability of moving from zero to
one and $b$ the probability of moving from one to zero. On a two-state space the new mass
of one is an affine function of its previous mass, with slope $1-a-b$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition matrix, pp. 35–36; §4.3, graph squaring and Lemma 4.30, p. 106. Vadhan
evolves walk probabilities by transition rows. This coordinate records both binary rows in one
affine function. -/
noncomputable def step (a b x : ℝ) := a+(1-a-b)*x

/-- **Stochastic square-root candidates.** For a nonidentity observed binary walk with
crossing probabilities $A,B$, a candidate slope $h$ determines its two crossing probabilities
as $A/(1+h)$ and $B/(1+h)$. This predicate requires both candidates to be valid probabilities,
so a formal negative square root is not accepted solely on the basis of its square.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition matrix, pp. 35–36; §4.3, graph squaring and Lemma 4.30, p. 106. The
source squares regular walks to improve expansion. The inverse feasibility constraints below are
specific to stochastic binary rows. -/
def admissible (a b : ℝ) := 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1

/-- **All stochastic one-step aliases of a nonidentity observation.** For a stochastic walk,
assume its two crossing probabilities have positive sum. A real pair gives a
stochastic square root exactly when the observed slope is nonnegative and one of its two
signed square roots yields the stated valid rows. A negative observed slope cannot arise
from squaring a binary stochastic kernel. Equality of the two-step laws is quantified only
on initial probabilities in the unit interval.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition matrix, pp. 35–36; §4.3, graph squaring and Lemma 4.30, p. 106. Vadhan
gives a forward squaring rule for spectral expansion. This converse identifies all one-step
binary kernels rather than only a possible eigenvalue. -/
theorem classify (A B a b : ℝ) (nonid : 0 < A + B) :
    (admissible a b ∧ ∀ x : ℝ,0 ≤ x → x ≤ 1 → step a b (step a b x)=step A B x) ↔
      0 ≤ 1-A-B ∧ ∃ h : ℝ,(h=Real.sqrt (1-A-B) ∨ h= -Real.sqrt (1-A-B)) ∧
        a=A/(1+h) ∧ b=B/(1+h) ∧ admissible a b := by
  let s := 1-a-b
  have sq x : step a b (step a b x)=a*(1+s)+s^2*x := by dsimp [step,s]; ring
  constructor
  · rintro ⟨ok,all⟩; have l := all 0 le_rfl (by norm_num); have r := all 1 (by norm_num) le_rfl
    rw [sq] at l r; dsimp [step] at l r; have z : s^2=1-A-B := by linarith
    have d : 0 ≤ 1-A-B := z ▸ sq_nonneg s
    have hs : s=Real.sqrt (1-A-B) ∨ s= -Real.sqrt (1-A-B) :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (z.trans (Real.sq_sqrt d).symm)
    have nz : 1+s ≠ 0 := by
      intro e; have m : s= -1 := by linarith
      rw [m] at z; linarith
    refine ⟨d,s,hs,(eq_div_iff nz).mpr (by linarith),?_,ok⟩
    apply (eq_div_iff nz).mpr; have t : a+b=1-s := by dsimp [s]; ring
    nlinarith [congrArg (fun v : ℝ ↦ v*(1+s)) t]
  · rintro ⟨d,h,sign,ea,eb,ok⟩
    have hz : h^2=1-A-B := by
      rcases sign with l|l <;> rw [l] <;> simp [Real.sq_sqrt d]
    have nz : 1+h ≠ 0 := by
      intro e; have m : h= -1 := by linarith
      rw [m] at hz; linarith
    have av := (eq_div_iff nz).mp ea; have bv := (eq_div_iff nz).mp eb
    have sh : s=h := by apply (mul_right_cancel₀ nz); dsimp [s]; nlinarith
    refine ⟨ok,fun x _ _ ↦ ?_⟩; rw [sq,sh,hz,av]; rfl

/-- **The identity observation has exactly two roots.** If two steps always return the
initial binary law, a stochastic one-step walk either stays put with certainty or exchanges
the states with certainty. The latter possibility is lost by taking only a nonnegative root.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition matrix, pp. 35–36; §4.3, graph squaring and Lemma 4.30, p. 106. The
source notes periodic behavior of walks. This exhausts the identity case for two states. -/
theorem identity (a b : ℝ) (ok : admissible a b) :
    (∀ x : ℝ,0 ≤ x → x ≤ 1 → step a b (step a b x)=x) ↔ (a=0 ∧ b=0) ∨ (a=1 ∧ b=1) := by
  obtain ⟨ha,ua,hb,ub⟩ := ok; constructor
  · intro all; have l := all 0 le_rfl (by norm_num); have r := all 1 (by norm_num) le_rfl
    dsimp [step] at l r; have e : (1-a-b)^2=1^2 := by nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h <;> grind
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) x _ _ <;> simp [step]

end MathlibExt.Probability.BinaryWalkSquareRootAliases
