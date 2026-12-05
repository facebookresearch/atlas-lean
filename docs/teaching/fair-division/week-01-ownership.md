# Week 1: Ownership and feasibility

**Goal.** Model an allocation of indivisible goods as a function from goods to agents, read off each agent's bundle as a fiber of that function, and prove that the bundles partition the goods. Contrast this with a partial allocation, in which a good may have no owner.

**Prerequisites.** Finite sets, functions, preimages, and what it means for a family of sets to be pairwise disjoint and to cover a set.

## The model

Fix a finite set `N` of agents and a finite set `M` of goods. An **allocation** is a function `A : M → N`. The **bundle** of agent `i` is the fiber

  `Aᵢ = { g ∈ M : A(g) = i }`.

A bundle may be empty. Because `A` is a function, each good has exactly one owner: it lies in at least one bundle (coverage) and in at most one (disjointness). This is the model of Bouveret, Chevaleyre and Maudet, *Handbook of Computational Social Choice* (2016), §12.1.

**Lean.** `bundle A i` in [`Indivisible.lean`](../../../MathlibExt/GameTheory/FairDivision/Indivisible.lean) is the finset of goods `g` with `A g = i`. The Lean example `unique_holder` in [`DraftExercises.lean`](../../../MathlibExtTest/GameTheory/FairDivision/DraftExercises.lean) proves that every good lies in exactly one bundle, for any finite goods and any agents; `disjoint_not_complete` in the same file shows that giving no good to anyone produces disjoint bundles that do not cover a nonempty set of goods.

A **partial allocation** is a function `A : M → N ∪ {none}`. Its bundles are still pairwise disjoint, but goods with owner `none` lie in no bundle. Lean uses this model, with `Option`, for the intermediate states of envy-cycle elimination in [`EnvyCycleElimination.lean`](../../../MathlibExt/GameTheory/FairDivision/EnvyCycleElimination.lean). Every fairness definition later in Part I is stated for complete allocations unless it says otherwise; week 3 shows a statement that becomes false for partial ones.

**Why the partition matters.** For any function `w : M → ℝ`, summing first over agents and then over each bundle counts every good exactly once:

  `∑ᵢ ∑_{g ∈ Aᵢ} w(g) = ∑_{g ∈ M} w(g)`.

This identity drives the proof in week 3 that envy-freeness implies proportionality, where Lean uses Mathlib's `Finset.sum_fiberwise`.

## Exercises

**1.1 (warm-up).** Take the split: goods `0, 1, 2`, agents `0, 1`, with `A(0) = 1`, `A(1) = 0`, `A(2) = 1`. Write both bundles and check coverage and disjointness. Now keep the same map but declare a third agent `2`. Is `A` still a complete allocation? What is the third bundle?

**1.2 (application).** With three goods and two agents, how many complete allocations are there? In how many is every bundle nonempty? How many partial allocations are there? Give one partial allocation whose bundles are disjoint but do not cover the goods, and say which of the two partition properties fails.

**1.3 (challenge).** Prove that for every function `A : M → N` the bundles are pairwise disjoint and their union is `M`. Conversely, prove that if `(Bᵢ)_{i ∈ N}` is a family of pairwise disjoint subsets of `M` whose union is `M`, there is exactly one function `A` with `Aᵢ = Bᵢ` for every `i`. Use the first half to prove the double-sum identity above for an arbitrary `w`.

## Worked solutions

**1.1.** `A₀ = {1}` and `A₁ = {0, 2}`. Every good appears once: goods `0` and `2` in `A₁`, good `1` in `A₀`, and `A₀ ∩ A₁ = ∅`. With a third agent, `A` is still a function from goods to agents, so it is still complete; `A₂ = ∅`. Empty bundles are allowed. Lean: the bundles of the split are computed by `decide` in the [`PositiveGoods` tests](../../../MathlibExtTest/GameTheory/FairDivision/PositiveGoods.lean); the third-agent variant is checked by hand.

**1.2.** A complete allocation chooses an owner for each good independently: `2³ = 8`. Exactly two of them give every good to one agent, so `8 − 2 = 6` have both bundles nonempty. A partial allocation chooses one of three options (agent `0`, agent `1`, nobody) per good: `3³ = 27`. Example: `A(0) = 1`, `A(1) = 0`, `A(2) = none`. Its bundles `{1}` and `{0}` are disjoint; coverage fails because good `2` is in neither. Checked by hand; `disjoint_not_complete` is the one-good Lean example of the same failure.

**1.3.** *Disjoint:* if `g ∈ Aᵢ ∩ Aⱼ` then `A(g) = i` and `A(g) = j`, so `i = j`. *Cover:* every `g` lies in `A_{A(g)}`. Together these are `unique_holder`. *Converse:* define `A(g)` to be the unique `i` with `g ∈ Bᵢ`; one exists by coverage and at most one by disjointness. Then `g ∈ Aᵢ ⇔ A(g) = i ⇔ g ∈ Bᵢ`, and any other function with the same fibers sends each `g` to the same `i`. *Double sum:* the sets `Aᵢ` partition `M`, so the finite sum over `M` splits as the sum over the parts. Disjointness prevents double counting; coverage prevents omission. For a partial allocation the left side omits the unassigned goods, which is exactly what week 3 exploits. The converse and the double sum are checked by hand.
