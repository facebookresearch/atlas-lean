/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Mean extinction time under binomial catastrophes with and without dispersion

Three growth models struck by binomial catastrophes, and the mean time each takes to die out.
A colony starts with one individual, gains individuals as a Poisson process of rate `λ > 0`, and
is struck at rate `1` by a catastrophe that each individual survives with probability `p`,
independently of the others.

* Without dispersion the survivors stay together, so the colony size is a Markov chain on `ℕ`:
  `IsColonyLaw` is its Kolmogorov forward equation, with the extinction state `0` absorbing.
* With dispersion the colonies are independent, so the number of colonies is a continuous-time
  branching process in which each colony lives an exponential time of rate `1` and is replaced
  by its offspring: `IsBranchingLaw` is its forward equation. On the rooted tree with `d`
  children per vertex each survivor picks a child and only one survivor per child founds a
  colony, which gives the offspring law `treeOffspring`; without a spatial restriction every
  survivor founds a colony, which gives `starOffspring`.

`meanExtinctionTime` reads `E[τ] = ∫₀^∞ P(τ > t) dt` off the law, as a value in `ℝ≥0∞`, so that
the critical cases where the mean is infinite are stated as well.

## References

F. Duque, V. V. Junior, F. P. Machado and A. Roldán-Correa, "Extinction time in growth models
subject to binomial catastrophes", Journal of Statistical Mechanics: Theory and Experiment 2023
(2023), 103501, https://doi.org/10.1088/1742-5468/acf8bc; preprint arXiv:2302.02826v4,
https://doi.org/10.48550/arXiv.2302.02826. Section and result numbers cited in this file are
those of arXiv:2302.02826v4.
-/

@[expose] public section

namespace WantedExt.Biology.BinomialCatastropheExtinctionWanted

open Finset MeasureTheory

open scoped ENNReal

/-- The binomial catastrophe: a colony of size `i` is left with `j` individuals with probability
`(i choose j) p ^ j (1 - p) ^ (i - j)`, each individual surviving with probability `p`
independently of the others.

Source: Duque, Junior, Machado and Roldán-Correa, arXiv:2302.02826v4, Section 2.1. -/
noncomputable def catastrophe (p : ℝ) (i j : ℕ) : ℝ := i.choose j * p ^ j * (1 - p) ^ (i - j)

/-- `P t n` is the law of the colony size at time `t` in the growth model without dispersion,
started from one individual: at every time `P t` is a probability vector on `ℕ`, the colony gains
an individual at rate `λ`, a catastrophe strikes at rate `1`, and the extinction state `0` is
absorbing, so that `P t 0` is the probability of having died out by time `t`.

The forward equations alone need not determine `P`; asking `P t` to be a probability vector
picks out the law of the process, since every nonnegative solution dominates the minimal one,
which is honest here because births come at the bounded rate `λ` and the chain does not
explode.

Source: Duque, Junior, Machado and Roldán-Correa, arXiv:2302.02826v4, Section 2.2. -/
def IsColonyLaw (lam p : ℝ) (P : ℝ → ℕ → ℝ) : Prop :=
  (∀ n, P 0 n = if n = 1 then 1 else 0) ∧
    (∀ t : ℝ, 0 ≤ t → (∀ n, 0 ≤ P t n) ∧ HasSum (P t) 1) ∧
    (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun u => P u 0)
      (∑' i : ℕ, P t (i + 1) * catastrophe p (i + 1) 0) (Set.Ici 0) t) ∧
    ∀ (m : ℕ), 1 ≤ m → ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun u => P u m)
      (lam * (if m = 1 then 0 else P t (m - 1)) + (∑' i : ℕ, P t (i + m) * catastrophe p (i + m) m)
        - (lam + 1) * P t m) (Set.Ici 0) t

/-- `P t n` is the law of the number of colonies at time `t` in a continuous-time branching
process started from one colony, in which each colony lives an exponential time of rate `1` and
is then replaced by a number of colonies drawn from `b`: at every time `P t` is a probability
vector on `ℕ` and solves the forward equations.

The forward equations alone leave `P` free, since the `m`-th determines `P t (m + 1)` from the
lower states; as for `IsColonyLaw`, asking `P t` to be a probability vector picks out the law of
the process, which is non-explosive for the offspring laws used here.

Source: Duque, Junior, Machado and Roldán-Correa, arXiv:2302.02826v4, Section 2.5. -/
def IsBranchingLaw (b : ℕ → ℝ) (P : ℝ → ℕ → ℝ) : Prop :=
  (∀ n, P 0 n = if n = 1 then 1 else 0) ∧
    (∀ t : ℝ, 0 ≤ t → (∀ n, 0 ≤ P t n) ∧ HasSum (P t) 1) ∧
    ∀ (m : ℕ) (t : ℝ), 0 ≤ t → HasDerivWithinAt (fun u => P u m)
      ((∑ n ∈ Icc 1 (m + 1), P t n * n * b (m + 1 - n)) - m * P t m) (Set.Ici 0) t

/-- The mean extinction time `E[τ] = ∫₀^∞ P(τ > t) dt` of a model whose law is `P`, with `P t 0`
the probability of having died out by time `t`; it is `⊤` when the mean is infinite.

Source: Duque, Junior, Machado and Roldán-Correa, arXiv:2302.02826v4, Section 2. -/
noncomputable def meanExtinctionTime (P : ℝ → ℕ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 - P t 0)

/-- The law of the colony size when the catastrophe strikes: the colony starts with one
individual and grows as a Poisson process of rate `λ` for an exponential time of rate `1`, so
its size is `n ≥ 1` with probability `λ ^ (n - 1) / (1 + λ) ^ n`.

Source: Duque, Junior, Machado and Roldán-Correa, arXiv:2302.02826v4, Section 2.5. -/
noncomputable def sizeAtCatastrophe (lam : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else lam ^ (n - 1) / (1 + lam) ^ n

/-- The law of the number of survivors of the catastrophe that strikes a colony.

Source: Duque, Junior, Machado and Roldán-Correa, arXiv:2302.02826v4, Section 2.5. -/
noncomputable def survivors (lam p : ℝ) (z : ℕ) : ℝ :=
  ∑' n : ℕ, sizeAtCatastrophe lam n * catastrophe p n z

/-- The offspring law of the model with dispersion and no spatial restriction: every survivor
founds a colony, so the offspring of a colony is its number of survivors.

Source: Duque, Junior, Machado and Roldán-Correa, arXiv:2302.02826v4, Sections 2.4 and 2.5. -/
noncomputable def starOffspring (lam p : ℝ) (k : ℕ) : ℝ := survivors lam p k

/-- The number of ways to label `z` survivors with exactly `k` of the `d` child vertices, as a
multiple of `d ^ z`: `(d choose k)` times the number of surjections from `z` items onto `k`
labels, by inclusion and exclusion.

Source: Duque, Junior, Machado and Roldán-Correa, arXiv:2302.02826v4, Section 2.5, the
proportion `p_{n,k}`. -/
noncomputable def labelOffspring (d z k : ℕ) : ℝ :=
  d.choose k * (∑ i ∈ range (k + 1), (-1) ^ i * k.choose i * ((k - i : ℕ) : ℝ) ^ z) / (d : ℝ) ^ z

/-- The offspring law of the model with dispersion on the rooted tree with `d` children per
vertex: each survivor picks a child vertex uniformly at random, and at each chosen vertex exactly
one survivor founds a colony, so the offspring of a colony is the number of child vertices its
survivors reach.

Source: Duque, Junior, Machado and Roldán-Correa, arXiv:2302.02826v4, Sections 2.3 and 2.5. -/
noncomputable def treeOffspring (d : ℕ) (lam p : ℝ) (k : ℕ) : ℝ :=
  ∑' z : ℕ, survivors lam p z * labelOffspring d z k

/-- The quantity `g(λ, p)` of the mean extinction time on the tree with three children per
vertex.

Source: Duque, Junior, Machado and Roldán-Correa, arXiv:2302.02826v4, equation (2.1). -/
noncomputable def gFun (lam p : ℝ) : ℝ :=
  Real.sqrt (lam ^ 2 * p ^ 3 * (lam + 1) * (6 + lam * p - 3 * p) /
    ((lam * p + 3) * (lam * p + 1)))

/-- **Mean extinction time without dispersion.** A colony that keeps its survivors together dies
out almost surely, and its mean extinction time is
`E[τ_A] = (∏_{k ≥ 0} (1 + λ p ^ k) - 1) / λ`.

Source: F. Duque, V. V. Junior, F. P. Machado and A. Roldán-Correa, "Extinction time in growth
models subject to binomial catastrophes", Journal of Statistical Mechanics: Theory and
Experiment 2023 (2023), 103501, https://doi.org/10.1088/1742-5468/acf8bc; arXiv:2302.02826v4,
Theorem 2.1. -/
theorem_wanted meanExtinctionTime_colony (lam p : ℝ) (hlam : 0 < lam) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (P : ℝ → ℕ → ℝ) (hP : IsColonyLaw lam p P) :
    meanExtinctionTime P = ENNReal.ofReal (((∏' k : ℕ, (1 + lam * p ^ k)) - 1) / lam)

/-- **Mean extinction time with dispersion on the binary tree.** On the rooted tree with two
children per vertex, the mean extinction time is
`E[τ₂] = (λ p + 1)(λ p + 2) / (λ p² (λ + 1)) · log[(1 - p)(λ p + 2) /
((1 - p)(λ p + 2) - λ p² (λ + 1))]` below the critical survival probability `2 / (λ + 2)`, and it
is infinite at that value.

Source: F. Duque, V. V. Junior, F. P. Machado and A. Roldán-Correa, "Extinction time in growth
models subject to binomial catastrophes", Journal of Statistical Mechanics: Theory and
Experiment 2023 (2023), 103501, https://doi.org/10.1088/1742-5468/acf8bc; arXiv:2302.02826v4,
Theorem 2.3 (i). -/
theorem_wanted meanExtinctionTime_tree_two (lam p : ℝ) (hlam : 0 < lam)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (P : ℝ → ℕ → ℝ) (hP : IsBranchingLaw (treeOffspring 2 lam p) P) :
    (p < 2 / (lam + 2) → meanExtinctionTime P = ENNReal.ofReal
      ((lam * p + 1) * (lam * p + 2) / (lam * p ^ 2 * (lam + 1)) *
        Real.log ((1 - p) * (lam * p + 2) /
          ((1 - p) * (lam * p + 2) - lam * p ^ 2 * (lam + 1))))) ∧
      (p = 2 / (lam + 2) → meanExtinctionTime P = ⊤)

/-- **Mean extinction time with dispersion on the ternary tree.** On the rooted tree with three
children per vertex, the mean extinction time is
`E[τ₃] = (2 λ p + 3) / (2 g(λ, p)) · log[(3 - 3p - λ p + g(λ, p)) / (3 - 3p - λ p - g(λ, p))]`
below the critical survival probability `3 / (2 λ + 3)`, and it is infinite at that value.

Source: F. Duque, V. V. Junior, F. P. Machado and A. Roldán-Correa, "Extinction time in growth
models subject to binomial catastrophes", Journal of Statistical Mechanics: Theory and
Experiment 2023 (2023), 103501, https://doi.org/10.1088/1742-5468/acf8bc; arXiv:2302.02826v4,
Theorem 2.3 (ii). -/
theorem_wanted meanExtinctionTime_tree_three (lam p : ℝ) (hlam : 0 < lam)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (P : ℝ → ℕ → ℝ) (hP : IsBranchingLaw (treeOffspring 3 lam p) P) :
    (p < 3 / (2 * lam + 3) → meanExtinctionTime P = ENNReal.ofReal
      ((2 * lam * p + 3) / (2 * gFun lam p) *
        Real.log ((3 - 3 * p - lam * p + gFun lam p) /
          (3 - 3 * p - lam * p - gFun lam p)))) ∧
      (p = 3 / (2 * lam + 3) → meanExtinctionTime P = ⊤)

/-- **Mean extinction time with dispersion and no spatial restriction.** When every survivor
founds its own colony, the mean extinction time is
`E[τ_*] = 1 - (λ + 1) / λ · log[1 - λ p / (1 - p)]` below the critical survival probability
`1 / (λ + 1)`, and it is infinite at that value.

Source: F. Duque, V. V. Junior, F. P. Machado and A. Roldán-Correa, "Extinction time in growth
models subject to binomial catastrophes", Journal of Statistical Mechanics: Theory and
Experiment 2023 (2023), 103501, https://doi.org/10.1088/1742-5468/acf8bc; arXiv:2302.02826v4,
Theorem 2.4. -/
theorem_wanted meanExtinctionTime_star (lam p : ℝ) (hlam : 0 < lam) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (P : ℝ → ℕ → ℝ) (hP : IsBranchingLaw (starOffspring lam p) P) :
    (p < 1 / (lam + 1) → meanExtinctionTime P =
      ENNReal.ofReal (1 - (lam + 1) / lam * Real.log (1 - lam * p / (1 - p)))) ∧
      (p = 1 / (lam + 1) → meanExtinctionTime P = ⊤)

/-- **Unrestricted dispersion always prolongs the mean time to extinction.** Below the critical
survival probability `1 / (λ + 1)`, the colony that keeps its survivors together dies out sooner
on average than the model in which every survivor founds its own colony.

Source: F. Duque, V. V. Junior, F. P. Machado and A. Roldán-Correa, "Extinction time in growth
models subject to binomial catastrophes", Journal of Statistical Mechanics: Theory and
Experiment 2023 (2023), 103501, https://doi.org/10.1088/1742-5468/acf8bc; arXiv:2302.02826v4,
Proposition 3.5. -/
theorem_wanted meanExtinctionTime_colony_lt_star (lam p : ℝ) (hlam : 0 < lam)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hcrit : p < 1 / (lam + 1))
    (PA : ℝ → ℕ → ℝ) (hPA : IsColonyLaw lam p PA)
    (PS : ℝ → ℕ → ℝ) (hPS : IsBranchingLaw (starOffspring lam p) PS) :
    meanExtinctionTime PA < meanExtinctionTime PS

/-- **Dispersion on the binary tree prolongs the mean time to extinction exactly when the
`q`-product is small enough.** Below the critical survival probability `2 / (λ + 2)`, the colony
without dispersion dies out sooner on average than the model on the rooted tree with two children
per vertex if and only if
`∏_{k ≥ 0} (1 + λ p ^ k) < 1 + (λ p + 1)(λ p + 2) / (p² (λ + 1)) ·
log[(1 - p)(λ p + 2) / ((1 - p)(λ p + 2) - λ p² (λ + 1))]`, and the two means are equal exactly
when that inequality is an equality. Which model lasts longer therefore depends on `λ` and `p`;
the source settles that numerically, which is not stated here.

Source: F. Duque, V. V. Junior, F. P. Machado and A. Roldán-Correa, "Extinction time in growth
models subject to binomial catastrophes", Journal of Statistical Mechanics: Theory and
Experiment 2023 (2023), 103501, https://doi.org/10.1088/1742-5468/acf8bc; arXiv:2302.02826v4,
Proposition 3.1. -/
theorem_wanted meanExtinctionTime_colony_lt_tree_two_iff (lam p : ℝ) (hlam : 0 < lam)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hcrit : p < 2 / (lam + 2))
    (PA : ℝ → ℕ → ℝ) (hPA : IsColonyLaw lam p PA)
    (P2 : ℝ → ℕ → ℝ) (hP2 : IsBranchingLaw (treeOffspring 2 lam p) P2) :
    let bound := 1 + (lam * p + 1) * (lam * p + 2) / (p ^ 2 * (lam + 1)) *
      Real.log ((1 - p) * (lam * p + 2) / ((1 - p) * (lam * p + 2) - lam * p ^ 2 * (lam + 1)))
    (meanExtinctionTime PA < meanExtinctionTime P2 ↔ (∏' k : ℕ, (1 + lam * p ^ k)) < bound) ∧
      (meanExtinctionTime PA = meanExtinctionTime P2 ↔ (∏' k : ℕ, (1 + lam * p ^ k)) = bound)

/-- **Dispersion on the ternary tree prolongs the mean time to extinction exactly when the
`q`-product is small enough.** Below the critical survival probability `3 / (2 λ + 3)`, the
colony without dispersion dies out sooner on average than the model on the rooted tree with three
children per vertex if and only if
`∏_{k ≥ 0} (1 + λ p ^ k) < 1 + λ (2 λ p + 3) / (2 g(λ, p)) ·
log[(3 - 3p - λ p + g(λ, p)) / (3 - 3p - λ p - g(λ, p))]`, and the two means are equal exactly
when that inequality is an equality.

Source: F. Duque, V. V. Junior, F. P. Machado and A. Roldán-Correa, "Extinction time in growth
models subject to binomial catastrophes", Journal of Statistical Mechanics: Theory and
Experiment 2023 (2023), 103501, https://doi.org/10.1088/1742-5468/acf8bc; arXiv:2302.02826v4,
Proposition 3.3. -/
theorem_wanted meanExtinctionTime_colony_lt_tree_three_iff (lam p : ℝ) (hlam : 0 < lam)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hcrit : p < 3 / (2 * lam + 3))
    (PA : ℝ → ℕ → ℝ) (hPA : IsColonyLaw lam p PA)
    (P3 : ℝ → ℕ → ℝ) (hP3 : IsBranchingLaw (treeOffspring 3 lam p) P3) :
    let bound := 1 + lam * (2 * lam * p + 3) / (2 * gFun lam p) *
      Real.log ((3 - 3 * p - lam * p + gFun lam p) / (3 - 3 * p - lam * p - gFun lam p))
    (meanExtinctionTime PA < meanExtinctionTime P3 ↔ (∏' k : ℕ, (1 + lam * p ^ k)) < bound) ∧
      (meanExtinctionTime PA = meanExtinctionTime P3 ↔ (∏' k : ℕ, (1 + lam * p ^ k)) = bound)

end WantedExt.Biology.BinomialCatastropheExtinctionWanted
