/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Energy accounting for random pair averaging

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, pp. 36–37; §4.1.2, Definition 4.5, p. 84. Vadhan iterates
a contraction of a fixed regular walk matrix. The stochastic pair update, exact decrement and
expected-energy iteration here are derived separately.
-/

@[expose] public section
namespace MathlibExt.Probability.PairAveragingEnergyBudget
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Average the endpoints.** Over finitely many real-valued sites, replace both endpoints
by their arithmetic mean and leave the other sites unchanged. Selecting the same site twice
has no effect.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, pp. 36–37; §4.1.2, Definition 4.5, p. 84. The book
evolves by one fixed walk matrix. Here the elementary averaging operation is randomly selected.
-/
noncomputable def smooth (f : I → ℝ) (i j x : I) := if x=i ∨ x=j then (f i+f j)/2 else f x

/-- **Energy about a fixed center.** Add the squared deviations from one specified real
number. Taking that number to be the initial site average gives the unnormalized dispersion.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, pp. 36–37; §4.1.2, Definition 4.5, p. 84. The source uses
a Euclidean norm about uniform. This profile energy for a random averaging operation is local. -/
noncomputable def energy (c : ℝ) (f : I → ℝ) := ∑ x, (f x-c)^2

private theorem pairSum (g : I → ℝ) (i j : I) (ne : i ≠ j) :
    (∑ x, g x) = (∑ x ∈ (univ.erase i).erase j, g x) + g j + g i := by
  rw [sum_erase_add _ _ (by simp [Ne.symm ne]),sum_erase_add _ _ (mem_univ i)]

/-- **Conservation and exact local decrement.** For a finite real profile, averaging the
two chosen sites preserves total mass and reduces energy by half their squared difference.
It does not matter which center is used, nor in which order the two endpoints were drawn.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, pp. 36–37; §4.1.2, Definition 4.5, p. 84. The exact
two-site decrement for a single elementary operation is derived here, not asserted by the
spectral contraction bound. -/
theorem localStep (f : I → ℝ) (c : ℝ) (i j : I) :
    (∑ x, smooth f i j x) = ∑ x, f x ∧
      2*(energy c f - energy c (smooth f i j)) = (f i-f j)^2 := by
  by_cases eq : i=j
  · subst j; have id : smooth f i i=f := by funext x; by_cases h : x=i <;> simp [smooth,h]
    simp [id]
  · let S := (univ.erase i).erase j
    have out x (m : x ∈ S) : smooth f i j x=f x := by
      have n := ne_of_mem_erase m; have k := ne_of_mem_erase (mem_of_mem_erase m); simp [smooth,n,k]
    have untouched (g : ℝ → ℝ) : (∑ x ∈ S,g (smooth f i j x)) = ∑ x ∈ S,g (f x) :=
      sum_congr rfl fun x m ↦ by rw [out x m]
    constructor
    · rw [pairSum (smooth f i j) i j eq,pairSum f i j eq]
      rw [show (∑ x ∈ S, smooth f i j x) = ∑ x ∈ S,f x from untouched id]
      simp [smooth]; ring
    · unfold energy; rw [pairSum _ i j eq,pairSum (fun x ↦ (smooth f i j x-c)^2) i j eq]
      rw [show (∑ x ∈ S,(smooth f i j x-c)^2) = ∑ x ∈ S,(f x-c)^2 from untouched (fun z ↦ (z-c)^2)]
      simp [smooth]; ring

/-- **Expectation after independent pair choices.** Draw from the same nonnegative unit-mass
ordered-pair law at each step. Evaluate a terminal real function of the resulting profile
by a finite recursion, starting at the specified initial site values.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, pp. 36–37; §4.1.2, Definition 4.5, p. 84. Vadhan iterates
a deterministic transition matrix. The random-update expectation used for this result is defined
here. -/
noncomputable def expected (p : I × I → ℝ) (F : (I → ℝ) → ℝ) : ℕ → (I → ℝ) → ℝ
  | 0,f => F f
  | n+1,f => ∑ e, p e*expected p F n (smooth f e.1 e.2)

/-- **Expected energy budget.** Let $p$ be nonnegative weights on ordered pairs of sites
summing to one, let $c$ be a center and $0≤g≤1$, and write
$D(v)=\sum_{(i,j)}p(i,j)(v(i)-v(j))^2$. Assume $D(v)\ge 2g\,E_c(v)$ for every profile $v$ of
a specified total, where $E_c$ is `energy c`. Then for a starting profile $f$ of that total,
the expected energy after one step equals $E_c(f)$ iff $f(i)=f(j)$ for every pair $(i,j)$ with
$p(i,j)>0$, and for every $n$ the expected energy after $n$ steps is at most
$(1-g)^n E_c(f)$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, pp. 36–37; §4.1.2, Definition 4.5, p. 84. Lemma 2.51
iterates the norm of a fixed kernel. Here both the equality certificate and iteration concern
expected squared energy of random updates. -/
theorem budget (p : I × I → ℝ) (hp : ∀ e, 0 ≤ p e) (unit : ∑ e, p e = 1) (c total g : ℝ)
    (hg : 0 ≤ g ∧ g ≤ 1) (cert : ∀ f : I → ℝ, (∑ i,f i) = total →
      2*g*energy c f ≤ ∑ e, p e*(f e.1-f e.2)^2) (f : I → ℝ) (mass : (∑ i,f i)=total) (n : ℕ) :
    (expected p (energy c) 1 f = energy c f ↔ ∀ e, 0 < p e → f e.1=f e.2) ∧
    expected p (energy c) n f ≤ (1-g)^n * energy c f := by
  have loss (v : I → ℝ) : 2*(energy c v - ∑ e, p e*energy c (smooth v e.1 e.2)) =
      ∑ e, p e*(v e.1-v e.2)^2 := by
    have ex (e : I × I) : p e * (v e.1-v e.2)^2 =
        2*(p e*energy c v) - 2*(p e*energy c (smooth v e.1 e.2)) := by
      rw [← (localStep v c e.1 e.2).2]; ring
    simp_rw [ex]; rw [sum_sub_distrib,← mul_sum,← mul_sum,← sum_mul,unit,one_mul]; ring
  constructor
  · have z := loss f; constructor
    · intro h e pe; change (∑ e, p e*energy c (smooth f e.1 e.2)) = energy c f at h
      rw [h,sub_self,mul_zero] at z
      have v := (sum_eq_zero_iff_of_nonneg (fun e _ ↦ mul_nonneg (hp e) (sq_nonneg _))).mp
        z.symm e (mem_univ _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp v).resolve_left pe.ne'))
    · intro h; have v : (∑ e, p e*(f e.1-f e.2)^2) = 0 := by
        apply sum_eq_zero; intro e _; by_cases k : p e=0
        · simp [k]
        · rw [h e ((hp e).lt_of_ne (Ne.symm k))]; ring
      change (∑ e, p e*energy c (smooth f e.1 e.2)) = energy c f; linarith
  · induction n generalizing f with
    | zero => simp [expected]
    | succ n ih =>
      have b := cert f mass; have l := loss f
      have one : (∑ e, p e*energy c (smooth f e.1 e.2)) ≤ (1-g)*energy c f := by linarith
      have m := sum_le_sum (s := univ) fun e _ ↦ mul_le_mul_of_nonneg_left
        (ih (smooth f e.1 e.2) ((localStep f c e.1 e.2).1.trans mass)) (hp e)
      simp_rw [show ∀ z : ℝ, ∀ e, p e*((1-g)^n*z) = (1-g)^n*(p e*z) by intros; ring,← mul_sum] at m
      exact m.trans ((mul_le_mul_of_nonneg_left one (pow_nonneg (sub_nonneg.mpr hg.2) _)).trans_eq
        (by rw [pow_succ]; ring))

end MathlibExt.Probability.PairAveragingEnergyBudget
