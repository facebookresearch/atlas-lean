# Interlacing for a Herglotz series with locally finite real poles

Let $S\subset\mathbb R$ have only finitely many points in each bounded interval, and assign a mass $m_s>0$ to each $s\in S$, with $\sum_{s\in S}m_s/(1+s^2)<\infty$. For $a\in\mathbb R$, $b\ge0$, put

$$
F(z)=a+bz+\sum_{s\in S}m_s\left(\frac1{s-z}-\frac{s}{1+s^2}\right).
$$

This series defines a meromorphic function on the plane with simple poles precisely at $S$, of residue $-m_s$ at $s$. Unless $F$ is constant, all its zeros are real and simple. Each open interval between two successive poles contains exactly one zero. If a first or last pole exists, its exterior interval contains at most one zero: to the left of the first pole a zero occurs exactly when $\lim_{x\to-\infty}F(x)<0$, and to the right of the last exactly when $\lim_{x\to+\infty}F(x)>0$ (extended-real limits). No finite total mass is required. With no atoms, that is with $S$ empty, $F=a+bz$; this includes the zero function, for which simplicity of zeros is not asserted.

## Depends on

- [Meromorphic function on a region](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/meromorphic-function-on-a-region.md)
- [Isolated singularity, removable singularity, pole and essential singularity](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/isolated-singularity-and-its-types.md)
- [Residue of a function at a point](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/residue.md)
- [Principal part with finitely many coefficients](principal-part.md)
- [Holomorphic function](../../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [Termwise differentiation of locally normally convergent holomorphic series](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/has-deriv-at-tsum.md)
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Intermediate value theorem](../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)

## Expansion

A good expansion links:

- the bound $|m_s\varphi_s(z)|\le 2(1+R)\,m_s/(1+s^2)$ for $|z|\le R$ and $|s|\ge 2R+1$, where $\varphi_s(z)=\frac1{s-z}-\frac{s}{1+s^2}$, giving [local normal convergence](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/converges-locally-normally-on.md) of the series off $S$;
- [locally uniform limits of holomorphic functions are holomorphic](../../cauchy-theory/locally-uniform-limit-of-holomorphic.md);
- [circle integrals of functions with simple poles](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/circle-integral-eq-sum-residue-of-simple.md), for the residue $-m_s$;
- the formula $F'(z)=b+\sum_{s\in S}m_s/(s-z)^2$ off $S$;
- the formula $\operatorname{Im}F(x+iy)=y\bigl(b+\sum_{s\in S}m_s/|s-x-iy|^2\bigr)$;
- the one-sided limits of $F$ at a pole: $+\infty$ from the left and $-\infty$ from the right;
- existence of extended-real limits of a monotone real function at $\pm\infty$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), AMS Graduate Studies in Mathematics 157 (2014), §3.4. The form of $F$, with the term $s/(1+s^2)$ in each summand and the condition $\sum_{s\in S}m_s/(1+s^2)<\infty$, follows the representation in Theorem 3.20, p. 121, taken for a measure with mass $m_s$ at each point $s$ of $S$. Theorem 3.20, (3.94)–(3.97), p. 121, gives the representation, integrability condition, holomorphy off the support and formulas for the imaginary part and derivative. Problem 3.28, p. 128, states the simplicity and interlacing of real zeros and poles for isolated point masses.

The main result here is the residue at each support point and the test for an exterior zero from the limit at infinity. The main result is derived here.
