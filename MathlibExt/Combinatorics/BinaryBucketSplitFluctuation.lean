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
# Pair separation under a fair bucket split

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static hashing, pp. 66–67. Vadhan defines pairwise
independent hashing and discusses collisions. The split-gain moments for fresh independent address
bits are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.BinaryBucketSplitFluctuation

/-- **Fair suffix-bit average.** Starting at signed load difference $s$, each of
$n$ remaining keys independently chooses one of two new buckets with equal probability.
The function returns the expectation of a score of the final signed difference.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static hashing, pp. 66–67. Vadhan considers hashing
distinct keys into buckets. Here the refining address bits are independent and fair. -/
noncomputable def avg (n : ℕ) (f : ℝ → ℝ) (s : ℝ) : ℝ := match n with
  | 0 => f s
  | k+1 => (avg k f (s+1)+avg k f (s-1))/2

/-- **Newly separated pairs.** For total load $n$ and signed difference $s$ after
a binary split, the number of originally colliding pairs that are separated is
$(n^2-s^2)/4$. The expression is also defined for arbitrary real $s$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static hashing, pp. 66–67. Vadhan discusses collisions
in static hash tables. This statistic concerns a single existing bucket split into two children.
-/
noncomputable def separated (n : ℕ) (s : ℝ) := ((n:ℝ)^2-s^2)/4

/-- **Mean, variance and one-key monotonicity for a fair split.** For $n$ resident
keys independently routed with fair bits, the mean separation gain is $n(n-1)/4$ and its
variance is $n(n-1)/8$. With $l,r$ keys on the two sides the gain is $lr$. Keeping every
old bit fixed, routing one more key to the left adds $r$ to the gain and routing it to
the right adds $l$. Empty and singleton buckets have zero gain and variance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static hashing, pp. 66–67. Vadhan defines pairwise
independent hashing; this statement assumes full independence of the new bits. The moment
formulas and the coupling are proved here. -/
theorem fluctuation (n : ℕ) :
    let mu := (n:ℝ)*(n-1)/4
    avg n (separated n) 0=mu ∧ avg n (fun s ↦ (separated n s-mu)^2) 0=(n:ℝ)*(n-1)/8 ∧
      ∀ l r : ℕ,l+r=n → separated n ((l:ℝ)-r)=l*r ∧
        separated (n+1) ((l:ℝ)+1-r)=separated n ((l:ℝ)-r)+r ∧
        separated (n+1) ((l:ℝ)-r-1)=separated n ((l:ℝ)-r)+l := by
  intro mu
  have poly (k : ℕ) (a b c s : ℝ) : avg k (fun x ↦ a*x^4+b*x^2+c) s=
      a*(s^4+6*k*s^2+3*(k:ℝ)^2-2*k)+b*(s^2+k)+c := by
    induction k generalizing s with
    | zero => simp [avg]
    | succ k ih => simp only [avg,ih,Nat.cast_succ]; ring
  have lin : separated n=(fun x ↦ 0*x^4+(-1/4)*x^2+(n:ℝ)^2/4) := by
    funext x; dsimp [separated]; ring
  have quad : (fun s ↦ (separated n s-mu)^2)=(fun x ↦
      (1/16)*x^4+(-((n:ℝ)^2/4-mu)/2)*x^2+((n:ℝ)^2/4-mu)^2) := by
    funext x; dsimp [separated]; ring
  refine ⟨?_,?_,?_⟩
  · rw [lin,poly]; dsimp [mu]; ring
  · rw [quad,poly]; dsimp [mu]; ring
  · rintro l r rfl; dsimp [separated]; push_cast; refine ⟨?_,?_,?_⟩ <;> ring

end MathlibExt.Combinatorics.BinaryBucketSplitFluctuation
