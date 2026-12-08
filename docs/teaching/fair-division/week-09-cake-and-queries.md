# Week 9: The cake model and Robertson–Webb queries

**Goal.** Represent an agent's preferences over a divisible cake `[0, 1]` as a probability measure, answer evaluation and cut queries exactly for piecewise-constant densities, and understand why a *least* cut point always exists while cut points in general are not unique.

**Prerequisites.** Part I is not needed. You need the intermediate value theorem, the notion of a closed set, and the facts that a measure is countably additive and that a probability measure has total mass `1`.

## The model

A **Robertson–Webb valuation** is a probability measure `μ` on `ℝ` with `μ(ℝ \ [0, 1]) = 0` in which every single point has measure zero. Two queries:

- **Eval** `eval(x, y) = μ((x, y])`, the value of the piece between `x` and `y` (reversed endpoints give `0`).
- **Cut** `cut(x, α)`: for a start `x ∈ [0, 1]` and target `0 ≤ α ≤ eval(x, 1)`, the **least** `z ∈ [x, 1]` with `eval(x, z) = α`.

Sources: Robertson and Webb, *Cake-Cutting Algorithms: Be Fair If You Can* (A K Peters, 1998); Procaccia, *Cake Cutting Algorithms*, Handbook of Computational Social Choice (2016), §13.2 (model) and §13.4.1 (query model).

**Lean.** In [`RobertsonWebb.lean`](../../../MathlibExt/GameTheory/FairDivision/RobertsonWebb.lean): `RWValuation`, `RWValuation.eval`, `RWValuation.cut` and its specification `RWValuation.cut_spec`; `PiecewiseConstantDensity` and `PiecewiseConstantDensity.toRWValuation`, which turns a finite list of intervals `(loₖ, hiₖ]` with nonnegative heights and mass `1` into a valuation. In [`CutAndChoose.lean`](../../../MathlibExt/GameTheory/FairDivision/CutAndChoose.lean): because points are null, `[x, y]` and `(x, y]` have the same value (`RWValuation.measureReal_Icc`); queries add, `eval(x, y) + eval(y, z) = eval(x, z)` for `x ≤ y ≤ z` (`RWValuation.eval_add_eval`); and the whole cake is worth `1` (`RWValuation.eval_zero_one`). Null points do **not** allow the same piece of positive measure to be given to two agents; an allocation is still a family of disjoint sets.

All exercises use piecewise-constant densities, so every answer is an exact rational number.

## Main result

**A least cut exists and is unique (Lean theorem `RWValuation.existsUnique_isLeast_cut`).** Fix `x ∈ [0, 1]` and `0 ≤ α ≤ eval(x, 1)`. Then `{z ∈ [x, 1] : eval(x, z) = α}` has exactly one least element.

**Proof intuition.** The function `F(z) = eval(x, z)` is the distribution function of `μ` shifted by a constant. It is monotone, and it is continuous because points are null: no jump can skip over a value. `F(x) = 0` and `F(1) = eval(x, 1) ≥ α`, so the intermediate value theorem gives some `z` with `F(z) = α`. The set of such `z` is closed and bounded below, so it contains its infimum. A least element is unique by definition; other elements need not be.

## Exercises

**9.1 (warm-up).** Let `D` have height `1/2` on `(0, 1/2]` and `3/2` on `(1/2, 1]`. Check that its mass is `1`. Compute `eval(0, 1/2)`, `eval(1/4, 3/4)`, `cut(0, 1/2)` and `cut(1/2, 1/2)`, checking first that each cut target is admissible.

**9.2 (application).** Let `P` have height `3/2` on `(0, 1/3]`, `0` on `(1/3, 2/3]` and `3/2` on `(2/3, 1]`. (a) Find every `z` with `eval(0, z) = 1/2` and the value of `cut(0, 1/2)`. (b) Compute `cut(1/3, 1/4)`. (c) Now let `μ` be half the length measure on `[0, 1]` plus half a unit point mass at `1/2`. Show that `μ` is not a Robertson–Webb valuation and that no `z` has `μ((0, z]) = 1/2`.

**9.3 (challenge).** (a) Prove `eval(x, y) + eval(y, z) = eval(x, z)` for `x ≤ y ≤ z` from countable additivity. (b) Give the pieces `[0, 1/2]` and `[1/2, 1]` to two agents. Is this an allocation? Compare with `[0, 0.6]` and `[0.4, 1]`. (c) For the density `2t` on `[0, 1]` (not piecewise constant), compute `cut(1/2, 1/2)` and explain why the query is a mathematical function, not an exact-arithmetic program.

## Worked solutions

**9.1.** Mass: `(1/2)(1/2) + (3/2)(1/2) = 1/4 + 3/4 = 1`. `eval(0, 1/2) = 1/4`. `eval(1/4, 3/4) = (1/2)(1/4) + (3/2)(1/4) = 1/2`. For `cut(0, 1/2)`: admissible since `eval(0, 1) = 1`; the first half contributes `1/4`, so we need `(3/2)(z − 1/2) = 1/4`, `z = 2/3`. For `cut(1/2, 1/2)`: `eval(1/2, 1) = 3/4 ≥ 1/2`, and `(3/2)(z − 1/2) = 1/2` gives `z = 5/6`. Both points are least because `F` is strictly increasing where the density is positive. Checked by hand.

**9.2.** (a) `eval(0, z) = (3/2) z` for `z ≤ 1/3`, equals `1/2` on the whole plateau `[1/3, 2/3]`, then increases. Every `z ∈ [1/3, 2/3]` attains `1/2`; the cut query returns the least, `1/3`. (b) From `1/3` the plateau contributes nothing up to `2/3`; then `(3/2)(z − 2/3) = 1/4` gives `z = 5/6`. (c) `μ({1/2}) = 1/2 ≠ 0`, so the null-singleton condition fails. `μ((0, z])` is `z/2` for `z < 1/2` (less than `1/4`) and jumps to `1/4 + 1/2 = 3/4` at `z = 1/2`, so the value `1/2` is skipped and the cut query has no answer. All three are checked by hand. Week 10 has the Lean versions of both phenomena: the plateau cutter of exercise 10.1 and the pure point mass of exercise 10.6.

The [`RobertsonWebb` tests](../../../MathlibExtTest/GameTheory/FairDivision/RobertsonWebb.lean) are Lean examples of the boundary facts: target `0` returns the start point, a target outside `[0, eval(x, 1)]` is never attained, and Lebesgue measure on `[0, 1]` is a valid valuation.

**9.3.** (a) For `x ≤ y ≤ z`, `(x, z]` is the disjoint union of `(x, y]` and `(y, z]`; additivity of `μ` on two disjoint measurable sets gives the identity, which is `RWValuation.eval_add_eval`. (b) `[0, 1/2] ∩ [1/2, 1] = {1/2}`, a null set, so the values are unaffected, but the point `1/2` is assigned twice; cut and choose in week 10 avoids this by using `[0, y]` and `(y, 1]`. With `[0, 0.6]` and `[0.4, 1]` the overlap `[0.4, 0.6]` has positive length: under the uniform valuation both agents would count `0.2` of the same cake. That is double assignment, not an allocation. (c) `eval(1/2, z) = z² − 1/4`, so `cut(1/2, 1/2)` solves `z² = 3/4`: `z = √3/2 ≈ 0.866`. A rational query has an irrational answer. The Lean `cut` is defined by choice from the existence theorem and computes nothing; exact answers come from proofs about specific valuations. Parts (b) and (c) are checked by hand.
