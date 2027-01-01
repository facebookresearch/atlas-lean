# Zero-integral domain of the position multiplier

In the complex Hilbert space $H=L^2(\mathbb R,dx)$ let $X$ be multiplication by the real coordinate, on its maximal domain

$$D(X)=\{f\in H:x\mapsto xf(x)\text{ belongs to }H\}.$$

The zero-integral restriction $X_0$ has the same action, $X_0 f=Xf$, on the domain $D_0=\{f\in D(X):\int_{\mathbb R}f(x)\,dx=0\}$. The graph norm on $D(X)$ is $\|f\|_X=(\|f\|_2^2+\|Xf\|_2^2)^{1/2}$. A core is a subspace whose restricted graph has closure equal to the full graph; density in the Hilbert norm alone is a different condition.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Closedness of a partial linear map](../../spectral-theory/partial-hilbert-operators/closed-partial-linear-map.md)
- [Strongly continuous contraction semigroups, generators and cores](../../strongly-continuous-contraction-semigroups.md): the definition of a core for a closed operator is by graph closure.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=85), 2nd ed., AMS Graduate Studies in Mathematics 157, §2.2, (2.15), p. 66; core and closure, pp. 71–72; the restriction (2.42), p. 73.
- Pinned Physlib: [QuantumMechanics.positionOperator](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/Position.lean#L351-L352 "QuantumMechanics.positionOperator") constructs the maximal coordinate multiplier in its position-space model, not its zero-integral restriction.
