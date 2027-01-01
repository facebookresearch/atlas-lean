# Compactly supported domain vectors form a multiplier core

Let $m:\mathbb R^d\to\mathbb C$ be measurable and finite almost everywhere, and let $M_m$ act by multiplication on $D(M_m)=\{f\in L^2(\mathbb R^d,\mu):mf\in L^2(\mathbb R^d,\mu)\}$, for a Borel measure $\mu$ for which this Hilbert space is separable. Restrict this operator to domain vectors vanishing almost everywhere outside a compact set. Its graph closure is $M_m$. Specifically, $f_n=\mathbf 1_{\{|x|\le n\}}f$ approaches $f$ in $L^2$ and $m f_n$ approaches $m f$ in $L^2$. When $m$ is real almost everywhere, the restriction is essentially self-adjoint: its closure is self-adjoint.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Indicator function of a set](../../../../Algebra/algebraic-identities/indicator-one.md)
- [Closedness of a partial linear map](../../spectral-theory/partial-hilbert-operators/closed-partial-linear-map.md)
- [Strongly continuous contraction semigroups, generators and cores](../../strongly-continuous-contraction-semigroups.md)
- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)

## Proof depends on

- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): apply to the squared tails of both the vector and its image.

## Expansion

Attach closedness of the maximal measurable multiplier, and its self-adjointness for a real symbol, from the maximal-domain adjoint computation (2.22)–(2.27), pp. 68–69, used after (2.41), pp. 72–73.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=84), 2nd ed., AMS Graduate Studies in Mathematics 157, §2.2, (2.15), p. 66, and (2.22)–(2.27), pp. 68–69; compact-support example (2.41) and truncation argument, pp. 72–73.
- Pinned Physlib: [QuantumMechanics.SpaceDHilbertSpace.mulOperator_isClosed](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/Multiplication.lean#L400-L402 "QuantumMechanics.SpaceDHilbertSpace.mulOperator_isClosed") gives closedness of the maximal multiplier in its space model, not the compact-support core assertion.
