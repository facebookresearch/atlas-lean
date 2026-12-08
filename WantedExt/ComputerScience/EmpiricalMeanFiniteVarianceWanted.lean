/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.FiniteProbability

@[expose] public section

open Finset
open MathlibExt.Probability.FiniteProbability

namespace MathlibExt.Probability.EmpiricalMeanFiniteVarianceWanted

/-- The three outcomes, indexed by `Fin 3`, are `-nη`, `0`, and `nη`. -/
noncomputable def threePointValue (n : ℕ) (η : ℝ) (x : Fin 3) : ℝ :=
  if x = 0 then -((n : ℝ) * η) else if x = 1 then 0 else (n : ℝ) * η

/-- The symmetric three-point weights with target variance `v`. -/
noncomputable def threePointWeight (n : ℕ) (v η : ℝ) (x : Fin 3) : ℝ :=
  if x = 1 then 1 - v / ((n : ℝ) ^ 2 * η ^ 2)
  else v / (2 * (n : ℝ) ^ 2 * η ^ 2)

open Classical in
/-- **Failure of the empirical mean under finite variance.** For `n ≥ 1`, `v > 0`,
`η > 0`, and `v < n²η²`, the symmetric three-point weights define a probability law
with the stated atom probabilities, mean zero, and variance `v`. Under the product
law on `Fin n → Fin 3`, the canonical sample mean has equal inclusive tails at
`η` and `-η`, bounded below by `v / (2nη²) * (1 - v / (n²η²))^(n - 1)`.
All probabilities and moments use real finite sums; the product weight represents
`n` independent observations with the same law.

Source: O. Catoni, *Challenging the empirical mean and empirical variance:
a deviation study*, Proposition 6.2, https://doi.org/10.1214/11-AIHP454.
Related discussion: L. Devroye, M. Lerasle, G. Lugosi, and R. I. Oliveira,
*Sub-Gaussian mean estimators*, Section 2.3.1, https://doi.org/10.1214/16-AOS1440. -/
theorem_wanted empiricalMean_threePoint_lowerBound
    (n : ℕ) (hn : 1 ≤ n) (v η : ℝ) (hv : 0 < v) (hη : 0 < η)
    (hvη : v < (n : ℝ) ^ 2 * η ^ 2) :
    let p := threePointWeight n v η
    let X := threePointValue n η
    let q := fun ω : Fin n → Fin 3 => ∏ i, p (ω i)
    let μhat := fun ω : Fin n → Fin 3 => sampleMean (fun i => X (ω i))
    (∀ x, 0 ≤ p x) ∧
    (∑ x, p x = 1) ∧
    prob p (univ.filter fun x => X x = (n : ℝ) * η) =
      v / (2 * (n : ℝ) ^ 2 * η ^ 2) ∧
    prob p (univ.filter fun x => X x = -((n : ℝ) * η)) =
      v / (2 * (n : ℝ) ^ 2 * η ^ 2) ∧
    prob p (univ.filter fun x => X x = 0) =
      1 - v / ((n : ℝ) ^ 2 * η ^ 2) ∧
    expectation p X = 0 ∧
    variance p X = v ∧
    (∀ ω, 0 ≤ q ω) ∧
    (∑ ω, q ω = 1) ∧
    prob q (univ.filter fun ω => η ≤ μhat ω) =
      prob q (univ.filter fun ω => μhat ω ≤ -η) ∧
    v / (2 * (n : ℝ) * η ^ 2) *
      (1 - v / ((n : ℝ) ^ 2 * η ^ 2)) ^ (n - 1) ≤
      prob q (univ.filter fun ω => η ≤ μhat ω)

end MathlibExt.Probability.EmpiricalMeanFiniteVarianceWanted
