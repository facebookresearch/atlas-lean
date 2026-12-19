/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.ExpectedUtility.VonNeumannMorgenstern
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact

@[expose] public section

open Convexity
open MathlibExt.Economics.ExpectedUtility

namespace MathlibExt.Economics.DesireForCommitment

noncomputable def menuValue {B : Type*} [Fintype B] {I J : ℕ}
    (w : Fin I → B → ℝ) (v : Fin J → B → ℝ) (x : Set (StdSimplex ℝ B)) : ℝ :=
  (∑ i, sSup (expectedUtility (w i) '' x)) -
    ∑ j, sSup (expectedUtility (v j) '' x)

/-- **Desire for commitment decomposes the positive states.** For finitely many, nonempty
prizes, suppose a preference on all closed nonempty menus of lotteries is represented by
`menuValue w v`, with at least one positive state, and every menu contains a lottery whose
singleton is weakly preferred to that menu. Then each positive expected-utility vector is
`aᵢ u + ∑ⱼ bᵢⱼ vⱼ + cᵢ 𝟙`, where `u = ∑ᵢ wᵢ - ∑ⱼ vⱼ`, `aᵢ` and `bᵢⱼ` are nonnegative,
`∑ᵢ aᵢ = 1`, and `∑ᵢ bᵢⱼ = 1` for every negative state. The constants `cᵢ` are unrestricted.
Here `R x y` means `x ≿ y`; `u` is identified with its expected utility on lotteries and
satisfies `u(β) = V({β})`. Suprema in `menuValue` are attained maxima on these menus, since
closed menus in the finite standard simplex are compact and expected utility is continuous.
Menus need not be convex or finite, and the negative family may be empty.

Source: E. Dekel, B. L. Lipman and A. Rustichini, *Temptation-driven preferences*, Review of
Economic Studies 76 (2009), 937–971, Appendix D, Lemma 6,
https://doi.org/10.1111/j.1467-937X.2009.00560.x. The coefficients are nonnegative, as in the
stated formulation; no strict positivity is imposed. -/
theorem_wanted exists_positive_states_decomposition
    (B : Type*) [Fintype B] [Nonempty B] (I J : ℕ) (hI : 1 ≤ I)
    (w : Fin I → B → ℝ) (v : Fin J → B → ℝ)
    (R : Set (StdSimplex ℝ B) → Set (StdSimplex ℝ B) → Prop)
    (hRepresentation : ∀ x y : Set (StdSimplex ℝ B),
      IsClosed x → x.Nonempty → IsClosed y → y.Nonempty →
        (R x y ↔ menuValue w v y ≤ menuValue w v x))
    (hDesireForCommitment : ∀ x : Set (StdSimplex ℝ B),
      IsClosed x → x.Nonempty → ∃ α ∈ x, R {α} x) :
    let u : B → ℝ := fun prize => (∑ i, w i prize) - ∑ j, v j prize
    ∃ (a : Fin I → ℝ) (c : Fin I → ℝ) (b : Fin I → Fin J → ℝ),
      (∀ i, 0 ≤ a i) ∧
      (∀ i j, 0 ≤ b i j) ∧
      (∑ i, a i) = 1 ∧
      (∀ j, (∑ i, b i j) = 1) ∧
      ∀ i prize, w i prize = a i * u prize + (∑ j, b i j * v j prize) + c i

end MathlibExt.Economics.DesireForCommitment
