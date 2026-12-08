# Lebesgue–Stieltjes measure of a monotone right-continuous function

Let $R$ be a linearly ordered set carrying its order topology, in which every closed bounded interval $[a, b]$ is compact, that is second countable and densely ordered, and give it its Borel σ-algebra; the real line is the main example. Let $f : R \to \mathbb{R}$ be monotone (nondecreasing) and right-continuous: for every $x$, $f(y) \to f(x)$ as $y \to x$ with $y \ge x$. Then there is a measure $\mu_f$ on $R$ with

$$\mu_f\big((a, b]\big) = \max\{f(b) - f(a),\, 0\} \quad \text{for all } a, b \in R.$$

## Proof sketch

The length $\ell((a, b]) = f(b) - f(a)$ of half-open intervals induces an outer measure $\mu^*(E) = \inf \sum_i \ell((a_i, b_i])$ over countable covers of $E$ by such intervals. Right-continuity of $f$ and compactness of closed bounded intervals give $\mu^*((a, b]) = f(b) - f(a)$ for $a \le b$, and every half-line $(a, \infty)$ splits every set additively, so the Borel sets are Carathéodory measurable and $\mu^*$ restricts to a measure on them.

## Sources

- Mathlib, [StieltjesFunction.measure_Ioc](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Stieltjes.lean#L528 "StieltjesFunction.measure_Ioc"), module `Mathlib.MeasureTheory.Measure.Stieltjes`, at the pinned Mathlib commit (the measure is `StieltjesFunction.measure`; the bound $\max\{\cdot, 0\}$ is `ENNReal.ofReal`).
