# Banach contraction principle

A contracting map of a nonempty complete metric space, one with $\operatorname{dist}(f(x), f(y)) \le K \operatorname{dist}(x, y)$ for all $x, y$ and some constant $K < 1$, has exactly one fixed point, and the iterates of every starting point converge to it geometrically fast.

## Idea

The iterates $x_n = f^{n}(x_0)$ satisfy

$$\operatorname{dist}(x_{n+1}, x_n) \le K^{n} \operatorname{dist}(x_1, x_0),$$

so they form a Cauchy sequence, which converges by completeness; continuity of $f$ makes the limit a fixed point, and two fixed points $x, y$ would satisfy $\operatorname{dist}(x, y) \le K \operatorname{dist}(x, y)$, forcing $x = y$. Summing the geometric series gives the error bound $K^{n} \operatorname{dist}(x_0, x_1)/(1 - K)$. The principle proves the Picard–Lindelöf theorem and the inverse function theorem, and in economics Blackwell's monotonicity and discounting conditions supply the contraction step in proofs that Bellman equations with discounting have unique solutions.

## Statements

- [Banach's fixed-point theorem: existence](fixed-point-is-fixed-pt.md)
- [Banach's fixed-point theorem: uniqueness](fixed-point-unique.md)
- [Iterates of a contracting map converge to its fixed point](tendsto-iterate-fixed-point.md)
- [A priori error bound for the iterates of a contracting map](apriori-dist-iterate-fixed-point-le.md)
- [Fixed points of maps contracting on a complete invariant set](exists-fixed-point-in-complete-invariant-set.md): with uniqueness, the fixed point lies in every complete invariant set containing a starting point
- [Blackwell's sufficient conditions for a contraction](blackwell-sufficient-conditions.md): an operator on bounded functions that is monotone and discounts is a contracting map
- [Contracting map](contracting-with.md): the definition
- [The fixed point of a contracting map](fixed-point.md): the point the statements are about
- [Uniform contraction family](one-step-and-mixed-composition-bounds.md): the uniform bound used for parameter continuity.
- [Summable mixed composition bound](summable-mixed-composition-bound.md): controls independently varying parameters in each block.
- [Distance to a fixed point from one displacement](distance-to-a-fixed-point-from-one-displacement.md): distance estimate for comparing fixed points.
- [Continuity from comparison at one fixed point](continuity-from-comparison-at-one-fixed-point.md): uniform contraction principle and its parameter estimate.
- [Error bounds for iteration with varying parameters](error-bounds-for-iteration-with-varying-parameters.md): one-step and accumulated errors relative to the limiting fixed point.
- [Iteration with a convergent parameter sequence](iteration-with-a-convergent-parameter-sequence.md): iteration while the parameter converges.
- [The fixed point of a contracting iterate](the-fixed-point-of-a-contracting-iterate.md): identifies the fixed point of an iterate.
- [Contracting blocks with independent parameters](continuity-and-contraction-of-mixed-parameter-blocks.md): continuity of finite compositions.
- [Moving iteration under summable composition bounds](moving-iteration-under-summable-composition-bounds.md): convergence under summable composition bounds.
