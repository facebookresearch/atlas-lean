# Interlacing for a Herglotz series with locally finite real poles

Let $S\subset\mathbb R$ have only finitely many points in each bounded interval, and assign a mass $m_s>0$ to each $s\in S$, with $\sum_{s\in S}m_s/(1+s^2)<\infty$. For $a\in\mathbb R$, $b\ge0$, put

$$
F(z)=a+bz+\sum_{s\in S}m_s\left(\frac1{s-z}-\frac{s}{1+s^2}\right).
$$

This series defines a meromorphic function on the plane with simple poles precisely at $S$, of residue $-m_s$ at $s$. Unless $F$ is constant, all its zeros are real and simple. Each open interval between two successive poles contains exactly one zero. If a first or last pole exists, its exterior interval contains at most one zero: to the left of the first pole a zero occurs exactly when $\lim_{x\to-\infty}F(x)<0$, and to the right of the last exactly when $\lim_{x\to+\infty}F(x)>0$ (extended-real limits). No finite total mass is required. With no atoms, that is with $S$ empty, $F=a+bz$; this includes the zero function, for which simplicity of zeros is not asserted.

## Depends on

- [Meromorphic function on a region](../../cauchy-theory/isolated-singularities/meromorphic-function-on-a-region.md)
- [Isolated singularity, removable singularity, pole and essential singularity](../../cauchy-theory/isolated-singularities/isolated-singularity-and-its-types.md)
- [Residue of a function at a point](../../cauchy-theory/residue-theorem/residue.md)
- [Principal part with finitely many coefficients](principal-part.md)
- [Holomorphic function](../../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [Termwise differentiation of locally normally convergent holomorphic series](../../../sequences-and-series/convergence/normal-convergence-of-series-of-functions/has-deriv-at-tsum.md)
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-theorem.md)
- [Intermediate value theorem](../../../real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), AMS Graduate Studies in Mathematics 157 (2014), §3.4. The form of $F$, with the term $s/(1+s^2)$ in each summand and the condition $\sum_{s\in S}m_s/(1+s^2)<\infty$, follows the representation in Theorem 3.20, p. 121, taken for a measure with mass $m_s$ at each point $s$ of $S$. The main result is derived here.
