# Interlacing for a Herglotz series with locally finite real poles

Let $S\subset\mathbb R$ have only finitely many points in each bounded interval, and assign a mass $m_s>0$ to each $s\in S$, with $\sum_{s\in S}m_s/(1+s^2)<\infty$. For $a\in\mathbb R$, $b\ge0$, put

$$
F(z)=a+bz+\sum_{s\in S}m_s\left(\frac1{s-z}-\frac{s}{1+s^2}\right).
$$

This series defines a meromorphic function on the plane with simple poles precisely at $S$, of residue $-m_s$ at $s$. Unless $F$ is constant, all its zeros are real and simple. Each open interval between two successive poles contains exactly one zero. If a first or last pole exists, its exterior interval contains at most one zero: to the left of the first pole a zero occurs exactly when $\lim_{x\to-\infty}F(x)<0$, and to the right of the last exactly when $\lim_{x\to+\infty}F(x)>0$ (extended-real limits). No finite total mass is required. With no atoms $F=a+bz$; this includes the zero function, for which simplicity of zeros is not asserted.

## Depends on

- [Principal part with finitely many coefficients](principal-part.md): at an atom $s$ the candidate principal part is $-m_s/(z-s)$ on a punctured neighborhood, so its residue has the opposite sign from its mass.
- [Holomorphic function](../../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md): holomorphy is asserted away from the locally finite real set; there is no condition at the point at infinity.

## Proof depends on

- [Termwise differentiation of locally normally convergent holomorphic series](../../../sequences-and-series/convergence/normal-convergence-of-series-of-functions/has-deriv-at-tsum.md): on any compact subset of $\mathbb C\setminus S$, the corrected summand is $[m_s/(1+s^2)](1+sz)/(s-z)$. For large $|s|$ the last ratio is uniformly bounded, so the series converges normally. Near one $s$ delete its term; the same estimate makes the remainder holomorphic on a small disk, giving the claimed principal part. Differentiation gives $F^{\prime}(z)=b+\sum_s m_s/(s-z)^2$. For $z=x+iy$ off the real line, $\operatorname{Im}F(z)=y(b+\sum_s m_s/|s-z|^2)$, which has the sign of $y$ if $b>0$ or any mass is present. Hence there is no nonreal zero.
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-theorem.md): on a pole-free real interval the derivative is strictly positive for a nonconstant series, so there is at most one zero and any such zero has nonzero derivative.
- [Intermediate value theorem](../../../real-functions/continuity-and-functional-equations/intermediate-value-theorem.md): at the left-hand pole of a bounded gap, the limit from its right is $-\infty$; at the right-hand pole the limit from its left is $+\infty$. The continuous function on the gap therefore crosses zero exactly once. On an outer interval use strict increase and its limit at the unbounded end. A limiting value of zero there is not itself an attained zero.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=140), AMS Graduate Studies in Mathematics 157 (2014), §3.4. The interlacing assertion for a discrete representing measure is posed as an exercise in Problem 3.28, printed p. 128. The regularized representation, integrability condition, imaginary part and derivative are Theorem 3.20, (3.94)–(3.97), p. 121. The explicit local-finiteness hypothesis ensures there is no finite accumulation point of poles; the outer-interval test is a consequence of monotonicity.
