/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Kernel.Composition.Comp

/-!
# Small sets, petite sets and the Doeblin minorization condition

Let `κ` be a kernel on a measurable space `α`, and write `κ ^ m` for its `m`-step kernel (the
`m`-th power in the monoid `Kernel α α`, whose product is composition). A measurable set `C` is
*small* if some iterate `κ ^ m`, `m ≥ 1`, dominates a fixed multiple `ε ν` of a probability
measure `ν` uniformly on `C`:

  `κ ^ m (x, A) ≥ ε ν(A)` for all `x ∈ C` and all measurable `A`, with `ε > 0`.

When `C` is the whole space this is the Doeblin (uniform) minorization condition. A measurable
set `C` is *petite* if the same domination holds for a sampled kernel
`K_a(x, A) = ∑_{n ≥ 1} a n κ ^ n (x, A)`, where `a` is a probability distribution on the
positive integers.

## Main definitions

* `ProbabilityTheory.Kernel.IsSmallSetWith κ C m ε ν`: `κ ^ m (x, A) ≥ ε ν(A)` for all `x ∈ C`
  and all measurable `A`.
* `ProbabilityTheory.Kernel.IsSmallSet κ C`: `C` is measurable and `IsSmallSetWith κ C m ε ν`
  for some `m ≥ 1`, some `ε > 0` and some probability measure `ν`.
* `ProbabilityTheory.Kernel.SatisfiesDoeblinMinorization κ`: the whole space is small.
* `ProbabilityTheory.Kernel.sampled κ a x A`: the sampled kernel `∑ₙ a n κ ^ n (x, A)`.
* `ProbabilityTheory.Kernel.IsPetiteSet κ C`: `C` is measurable and the sampled kernel of some
  probability distribution `a` on the positive integers dominates `ε ν` on `C`, for some `ε > 0`
  and some probability measure `ν`.

## Main results

* `IsSmallSetWith.le_one`, `IsPetiteSetWith.le_one`: for a Markov kernel and a probability
  measure `ν`, a minorization constant `ε` that holds at some point `x ∈ C` satisfies `ε ≤ 1`,
  because `κ ^ m (x, α) = ν(α) = 1` (respectively `K_a(x, α) = ∑ₙ a n = 1`).

## Implementation notes

* The definitions are made for every kernel on every measurable space. The sources assume a
  Markov kernel on a space with a countably generated σ-algebra; neither assumption is needed to
  state the definitions.
* The constant `ε` is a positive element of `ℝ≥0`, and measures and kernels take values in
  `ℝ≥0∞`.
* The bound `ε ≤ 1` needs a point of `C`: for the empty set every `ε` works.

## References

* S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, Springer (1993); page
  numbers refer to the authors' online first edition: §5.2, p. 109 (small sets) and §5.5,
  pp. 122–124 (petite sets).
* G. O. Roberts and J. S. Rosenthal, *General state space Markov chains and MCMC algorithms*,
  Probability Surveys 1 (2004), 20–71, §3 (small sets in §3.3).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α]

/-- **Minorization on a set.** `κ ^ m (x, A) ≥ ε ν(A)` for every `x ∈ C` and every measurable
set `A`, where `κ ^ m` is the `m`-step kernel of `κ`. -/
def IsSmallSetWith (κ : Kernel α α) (C : Set α) (m : ℕ) (ε : ℝ≥0) (ν : Measure α) : Prop :=
  ∀ x ∈ C, ∀ A : Set α, MeasurableSet A → (ε : ℝ≥0∞) * ν A ≤ (κ ^ m) x A

/-- **Small set** (Roberts and Rosenthal, §3.3). A set `C` is small for the kernel `κ` when it
is measurable and there are an integer `m ≥ 1`, a constant `ε > 0` and a probability measure `ν`
with `κ ^ m (x, A) ≥ ε ν(A)` for every `x ∈ C` and every measurable set `A`
(`IsSmallSetWith κ C m ε ν`). Meyn and Tweedie (p. 109) instead ask for `κ ^ m (x, A) ≥ ν_m(A)`
with a non-trivial measure `ν_m`; for a Markov kernel this defines the same sets (for nonempty
`C`, write `ν_m = ε ν` with `ε = ν_m(α) ≤ 1`). -/
def IsSmallSet (κ : Kernel α α) (C : Set α) : Prop :=
  MeasurableSet C ∧ ∃ m : ℕ, 1 ≤ m ∧ ∃ ε : ℝ≥0, 0 < ε ∧
    ∃ ν : Measure α, IsProbabilityMeasure ν ∧ IsSmallSetWith κ C m ε ν

/-- **Doeblin minorization condition** (uniform minorization): the whole space is a small set
for `κ`, that is, there are `m ≥ 1`, `ε > 0` and a probability measure `ν` with
`κ ^ m (x, A) ≥ ε ν(A)` for every point `x` and every measurable set `A`. -/
def SatisfiesDoeblinMinorization (κ : Kernel α α) : Prop :=
  IsSmallSet κ Set.univ

/-- The **sampled kernel** `K_a(x, A) = ∑ₙ a n κ ^ n (x, A)` of the kernel `κ` and the weights
`a : ℕ → ℝ≥0`, evaluated at the point `x` and the set `A`. -/
noncomputable def sampled (κ : Kernel α α) (a : ℕ → ℝ≥0) (x : α) (A : Set α) : ℝ≥0∞ :=
  ∑' n, (a n : ℝ≥0∞) * (κ ^ n) x A

/-- **Minorization of a sampled kernel on a set.** `K_a(x, A) ≥ ε ν(A)` for every `x ∈ C` and
every measurable set `A`, where `K_a = ∑ₙ a n κ ^ n` is the sampled kernel (`sampled`). -/
def IsPetiteSetWith (κ : Kernel α α) (C : Set α) (a : ℕ → ℝ≥0) (ε : ℝ≥0) (ν : Measure α) :
    Prop :=
  ∀ x ∈ C, ∀ A : Set α, MeasurableSet A → (ε : ℝ≥0∞) * ν A ≤ sampled κ a x A

/-- **Petite set**, in the form of the planned page. A set `C` is petite for the kernel `κ` when it
is measurable and there are a probability distribution `a` on the positive integers (`a 0 = 0`
and `∑ₙ a n = 1`), a constant `ε > 0` and a probability measure `ν` such that the sampled kernel
`K_a(x, A) = ∑_{n ≥ 1} a n κ ^ n (x, A)` satisfies `K_a(x, A) ≥ ε ν(A)` for every `x ∈ C` and every
measurable set `A` (`IsPetiteSetWith κ C a ε ν`). Meyn and Tweedie (pp. 122 and 124) use a
distribution `a` on `ℕ`, which may charge `0`, and a non-trivial measure `ν_a`; for a Markov kernel
this defines the same sets, by the shift `a(n) ↦ a(n - 1)`, which replaces `ν_a` by `ν_a κ`, and
by normalizing as for small sets (for nonempty `C`). -/
def IsPetiteSet (κ : Kernel α α) (C : Set α) : Prop :=
  MeasurableSet C ∧ ∃ a : ℕ → ℝ≥0, a 0 = 0 ∧ HasSum a 1 ∧ ∃ ε : ℝ≥0, 0 < ε ∧
    ∃ ν : Measure α, IsProbabilityMeasure ν ∧ IsPetiteSetWith κ C a ε ν

/-- The powers of a Markov kernel are Markov kernels. -/
private theorem isMarkovKernel_pow (κ : Kernel α α) [IsMarkovKernel κ] (n : ℕ) :
    IsMarkovKernel (κ ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact inferInstanceAs (IsMarkovKernel Kernel.id)
  | succ n ih =>
    rw [pow_succ]
    have := ih
    exact inferInstanceAs (IsMarkovKernel ((κ ^ n) ∘ₖ κ))

/-- **A minorization constant is at most one.** Let `κ` be a Markov kernel and `ν` a probability
measure. If `κ ^ m (x, A) ≥ ε ν(A)` for every `x ∈ C` and every measurable `A`, and `C` has a point
`x`, then `ε ≤ 1`, because `κ ^ m (x, α) = ν(α) = 1`. -/
theorem IsSmallSetWith.le_one {κ : Kernel α α} [IsMarkovKernel κ] {C : Set α} {m : ℕ}
    {ε : ℝ≥0} {ν : Measure α} [IsProbabilityMeasure ν] (h : IsSmallSetWith κ C m ε ν)
    {x : α} (hx : x ∈ C) : ε ≤ 1 := by
  have h1 := h x hx Set.univ MeasurableSet.univ
  have := isMarkovKernel_pow κ m
  rw [measure_univ, mul_one, measure_univ] at h1
  exact_mod_cast h1

/-- The sampled kernel of a Markov kernel at the whole space is the total weight:
`K_a(x, α) = ∑ₙ a n`. -/
theorem sampled_univ (κ : Kernel α α) [IsMarkovKernel κ] (a : ℕ → ℝ≥0) (x : α) :
    sampled κ a x Set.univ = ∑' n, (a n : ℝ≥0∞) := by
  unfold sampled
  congr 1
  funext n
  have := isMarkovKernel_pow κ n
  rw [measure_univ, mul_one]

/-- **A petite minorization constant is at most one.** Let `κ` be a Markov kernel, `ν` a
probability measure and `a` weights with `∑ₙ a n = 1`. If `K_a(x, A) ≥ ε ν(A)` for every
`x ∈ C` and every measurable `A`, and `C` has a point `x`, then `ε ≤ 1`, because
`K_a(x, α) = ∑ₙ a n = 1` and `ν(α) = 1`. -/
theorem IsPetiteSetWith.le_one {κ : Kernel α α} [IsMarkovKernel κ] {C : Set α}
    {a : ℕ → ℝ≥0} (ha : HasSum a 1) {ε : ℝ≥0} {ν : Measure α} [IsProbabilityMeasure ν]
    (h : IsPetiteSetWith κ C a ε ν) {x : α} (hx : x ∈ C) : ε ≤ 1 := by
  have h1 := h x hx Set.univ MeasurableSet.univ
  rw [measure_univ, mul_one, sampled_univ, ← ENNReal.coe_tsum ha.summable, ha.tsum_eq] at h1
  exact_mod_cast h1

end ProbabilityTheory.Kernel
