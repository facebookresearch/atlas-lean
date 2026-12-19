/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.PCP.LocalTest
public import Mathlib.InformationTheory.Hamming

@[expose] public section

namespace WantedExt.ComputerScience.StrictMajoritySamplingWanted

def strictMajority {n : ℕ} (x : Fin n → Bool) : Prop :=
  n < 2 * (Finset.univ.filter fun i => x i = true).card

def samplingTest (n m t : ℕ) :
    LocalTestWanted.LocalTest (Fin n) Bool (Fin m → Fin n) (Fin m) where
  query := fun p => p.1 p.2
  decision := fun _ answers =>
    decide (t < (Finset.univ.filter fun i => answers i = true).card)

def runSamples {n : ℕ} (x : Fin n → Bool) (t : ℕ) :
    List (Fin n) → ℕ → ℕ → Bool × ℕ
  | [], ones, steps => (decide (t < ones), steps + 1)
  | p :: ps, ones, steps =>
      runSamples x t ps (ones + (x p).toNat) (steps + 5)

/-- **Testing strict majority by sampling.** There is a universal constant $C > 0$ such that,
for every real accuracy $0 < ε ≤ 1$, there are a positive sample count $m ≤ C/ε²$ and an
integer cutoff $0 ≤ t ≤ m$, independent of the input length, such that $t < k$ is equivalent
to $k/m > 1/2 - ε/2$ for every integer $0 ≤ k ≤ m$.
For every binary string of nonzero length $n ≥ 4/ε$, the local test accepts strict-majority
strings with probability at least $2/3$, and accepts strings whose Hamming distance from every
strict-majority string is greater than $εn$ with probability at most $1/3$.
The seed is uniform on `Fin m → Fin n`, so the positions are independent uniform draws
with replacement, and `samplingTest` reads precisely those positions.

The direct-access cost model has an ideal uniform-address sampling primitive, with $m,t$
precomputed for fixed $ε$. A replay `runSamples x t (List.ofFn r) 0 0` charges five steps per
sample: a uniform draw, a direct bit read, a branch, a counter addition and loop control;
it charges one final integer comparison. For every input and seed, its answer agrees with
the local test and its step count is exactly $5m + 1$. Each step is charged
$w = log₂ n + log₂(m+1) + 4$ bit operations, where `log₂` is the integer floor logarithm.
There is a constant $K > 0$, chosen before the input length, such that the total charge is
at most $K(log₂ n + 1)$ for every such input and seed.

Sources: O. Goldreich, *Computational Complexity: A Conceptual Perspective*, Cambridge
University Press (2008), Exercise 10.9; O. Goldreich, *Introduction to Property Testing*,
Cambridge University Press (2017). -/
theorem_wanted exists_sampling_test :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1),
        ∃ m t : ℕ, 0 < m ∧ (m : ℝ) ≤ C / ε ^ 2 ∧ t ≤ m ∧
          (∀ (k : ℕ) (hk : k ≤ m), t < k ↔ (1 / 2 - ε / 2 : ℝ) < (k : ℝ) / m) ∧
          ∃ K : ℝ, 0 < K ∧
            ∀ (n : ℕ) [NeZero n] (hlen : 4 / ε ≤ (n : ℝ)) (x : Fin n → Bool),
              (strictMajority x →
                (2 / 3 : ℝ) ≤ (samplingTest n m t).acceptanceProb x) ∧
              ((∀ y : Fin n → Bool, strictMajority y → ε * n < (hammingDist x y : ℝ)) →
                (samplingTest n m t).acceptanceProb x ≤ (1 / 3 : ℝ)) ∧
              ∀ r : Fin m → Fin n,
                (runSamples x t (List.ofFn r) 0 0).1 =
                  (samplingTest n m t).decision r (fun i => x (r i)) ∧
                (runSamples x t (List.ofFn r) 0 0).2 = 5 * m + 1 ∧
                (((runSamples x t (List.ofFn r) 0 0).2 *
                    (Nat.log2 n + Nat.log2 (m + 1) + 4) : ℕ) : ℝ) ≤
                  K * ((Nat.log2 n : ℝ) + 1)

end WantedExt.ComputerScience.StrictMajoritySamplingWanted
