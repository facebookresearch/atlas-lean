/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.GrowthComparison

open scoped NNReal

@[expose] public section

namespace MathlibExt.GroupTheory.GrowthComparisonWanted

open GrowthComparison

/-- **Quasi-domination and quasi-equivalence of growth functions.** Generalized growth
functions are precisely the nondecreasing maps on the nonnegative reals. Quasi-domination
uses the same strictly positive constants in the affine changes of radius and value, at
every radius including zero. Mutual quasi-domination is an equivalence relation; its
classes carry the induced partial order, which is not total. A discrete growth function
is assumed nondecreasing, as recorded by `β : ℕ →o ℕ`; its ceiling and floor extensions
are quasi-equivalent.

Source: Clara Löh, *Geometric Group Theory*, Universität Regensburg lecture notes,
summer semester 2022, version of July 29, 2022, Definition 5.2.1 and
Examples 5.2.2–5.2.3, pp. 129–130:
<https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf>. -/
theorem_wanted quasiDomination_and_quasiEquivalence :
    (∀ f : ℝ≥0 → ℝ≥0, Monotone f ↔ ∃ F : GrowthFunction, ⇑F = f) ∧
    (∀ f g : GrowthFunction, QuasiDominated f g ↔
      ∃ c b : ℝ≥0, 0 < c ∧ 0 < b ∧ ∀ r : ℝ≥0, f r ≤ c * g (c * r + b) + b) ∧
    (∀ f g : GrowthFunction, QuasiEquivalent f g ↔
      QuasiDominated f g ∧ QuasiDominated g f) ∧
    Equivalence QuasiEquivalent ∧
    IsPartialOrder GrowthType (· ≤ ·) ∧
    (∀ f g : GrowthFunction, growthType f = growthType g ↔ QuasiEquivalent f g) ∧
    (∀ f g : GrowthFunction, growthType f ≤ growthType g ↔ QuasiDominated f g) ∧
    Function.Surjective growthType ∧
    (∃ a b : GrowthType, ¬ a ≤ b ∧ ¬ b ≤ a) ∧
    (∀ β : ℕ →o ℕ,
      (∀ r : ℝ≥0, ofNatCeil β r = (β ⌈(r : ℝ)⌉₊ : ℝ≥0)) ∧
      (∀ r : ℝ≥0, ofNatFloor β r = (β ⌊(r : ℝ)⌋₊ : ℝ≥0)) ∧
      QuasiEquivalent (ofNatCeil β) (ofNatFloor β))

end MathlibExt.GroupTheory.GrowthComparisonWanted
