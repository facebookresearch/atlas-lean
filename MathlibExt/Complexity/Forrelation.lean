/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCube
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Forrelation of two Boolean functions

A bit word is indexed by the set of coordinates at which its bit is `1`. Outputs are signs,
encoded by `true` for `1` and `false` for `-1`. The promise relation specifies the two allowed
answers for a pair of Boolean oracles; it does not assert an algorithm or a query bound.

## References

* Scott Aaronson and Andris Ambainis, *Forrelation: A Problem That Optimally Separates Quantum
  from Classical Computing*, SIAM Journal on Computing 47(3) (2018), 982–1038, §1.1.1.
-/

public section

namespace MathlibExt.Complexity

open BooleanCube Finset

variable {n : ℕ}

/-- **Forrelation of two Boolean functions.** For two Boolean functions on $n$ bits, identify
inputs with their sets of `1` coordinates and interpret each output as $1$ for true or $-1$
for false. With $N=2^n$, their forrelation is $N^{-1/2}\sum_y \hat f(y)g(y)$, with the Fourier
coefficient $\hat f$ normalized by $N^{-1}$. This includes $n=0$, where the sole input is empty.
See Aaronson and Ambainis, *Forrelation*, §1.1.1. -/
noncomputable def forrelation (f g : Finset (Fin n) → Bool) : ℝ :=
  (∑ y ∈ (univ : Finset (Fin n)).powerset,
    fourierCoeff univ (fun x ↦ cubeVal (f x)) y * cubeVal (g y)) / Real.sqrt (2 ^ n)

/-- **Fourier pairing for forrelation.** For two Boolean functions on $n$ bits, multiplying
forrelation by $\sqrt{2^n}$ recovers the sum of the products of the uniform Walsh coefficients of
the first sign-valued function with the values of the second. -/
theorem forrelation_mul_sqrt (f g : Finset (Fin n) → Bool) :
    forrelation f g * Real.sqrt (2 ^ n) =
      ∑ y ∈ (univ : Finset (Fin n)).powerset,
        fourierCoeff univ (fun x ↦ cubeVal (f x)) y * cubeVal (g y) := by
  have h : 0 < Real.sqrt (2 ^ n : ℝ) := by positivity
  exact div_mul_cancel₀ _ h.ne'

/-- **Normalized Walsh sum for forrelation.** For two Boolean functions on $n$ bits, with
inputs written as subsets and output signs $\sigma$, forrelation is the double sum of
$\sigma(f(x))(-1)^{|x\cap y|}\sigma(g(y))$ divided by $2^n\sqrt{2^n}$.
The exponent has the same parity as the bitwise dot product mod $2$. -/
theorem forrelation_eq_walsh_sum (f g : Finset (Fin n) → Bool) :
    forrelation f g =
      (∑ x ∈ (univ : Finset (Fin n)).powerset, ∑ y ∈ (univ : Finset (Fin n)).powerset,
        cubeVal (f x) * (-1 : ℝ) ^ (x ∩ y).card * cubeVal (g y)) /
        (2 ^ n * Real.sqrt (2 ^ n)) := by
  classical
  rw [forrelation, Finset.sum_comm, ← div_div]
  congr 1
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y _
  simp only [fourierCoeff, card_univ, Fintype.card_fin, fourierChar, inter_comm y,
    Finset.sum_mul, div_mul_eq_mul_div]

/-- **The absolute value of forrelation is at most one.** For every pair of Boolean functions
on $n$ bits, the forrelation of their sign-valued outputs lies in $[-1,1]$. -/
theorem abs_forrelation_le_one (f g : Finset (Fin n) → Bool) : |forrelation f g| ≤ 1 := by
  classical
  let E : Finset (Fin n) := univ
  have hsq (b : Bool) : cubeVal b ^ 2 = 1 := by
    rw [pow_two, cubeVal_mul_self]
  have hnorm (k : Finset (Fin n) → Bool) :
      (∑ x ∈ E.powerset, cubeVal (k x) ^ 2) = (2 ^ n : ℝ) := by
    simp [hsq, E]
  let F := fourierCoeff E (fun x ↦ cubeVal (f x))
  have hf : (∑ y ∈ E.powerset, F y ^ 2) = 1 := by
    change (∑ y ∈ E.powerset, fourierCoeff E (fun x ↦ cubeVal (f x)) y ^ 2) = 1
    rw [← fourier_plancherel, hnorm]
    simp [E]
  have hpos : 0 < Real.sqrt (2 ^ n : ℝ) := by positivity
  unfold forrelation
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, one_mul]
  change |∑ y ∈ E.powerset, F y * cubeVal (g y)| ≤ _
  calc
    _ ≤ ∑ y ∈ E.powerset, |F y| * |cubeVal (g y)| := by
      simpa only [abs_mul] using
        Finset.abs_sum_le_sum_abs (fun y ↦ F y * cubeVal (g y)) E.powerset
    _ ≤ _ := by
      simpa only [sq_abs, hf, hnorm, Real.sqrt_one, one_mul] using
        Real.sum_mul_le_sqrt_mul_sqrt E.powerset (fun y ↦ |F y|)
          (fun y ↦ |cubeVal (g y)|)

/-- **The Forrelation promise problem.** A pair of Boolean oracles $f,g$ on $n$ bits permits
answer `true` when $\Phi(f,g)\ge3/5$ and answer `false` when $|\Phi(f,g)|\le 1/100$.
Pairs outside both regions permit neither answer. See Aaronson and Ambainis, *Forrelation*,
§1.1.1. -/
def ForrelationPromise (f g : Finset (Fin n) → Bool) (answer : Bool) : Prop :=
  if answer then 3 / 5 ≤ forrelation f g else |forrelation f g| ≤ 1 / 100

/-- **The promise determines the answer.** An answer is valid exactly when at least one
Forrelation threshold holds, and the answer is true exactly when the upper threshold holds.
The thresholds are disjoint. -/
theorem forrelationPromise_iff (f g : Finset (Fin n) → Bool) (answer : Bool) :
    ForrelationPromise f g answer ↔
      (3 / 5 ≤ forrelation f g ∨ |forrelation f g| ≤ 1 / 100) ∧
        (answer = true ↔ 3 / 5 ≤ forrelation f g) := by
  have hdisjoint (h : |forrelation f g| ≤ 1 / 100) : ¬ 3 / 5 ≤ forrelation f g := by
    linarith [le_abs_self (forrelation f g)]
  cases answer
  · change |forrelation f g| ≤ 1 / 100 ↔ _
    refine ⟨fun h ↦ ⟨Or.inr h, ?_⟩,
      fun h ↦ h.1.resolve_left (fun h' ↦ Bool.false_ne_true (h.2.mpr h'))⟩
    exact ⟨fun h' ↦ (Bool.false_ne_true h').elim, fun h' ↦ (hdisjoint h h').elim⟩
  · change 3 / 5 ≤ forrelation f g ↔ _
    exact ⟨fun h ↦ ⟨Or.inl h, iff_of_true rfl h⟩, fun h ↦ h.2.mp rfl⟩

end MathlibExt.Complexity
