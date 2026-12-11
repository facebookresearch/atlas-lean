# Canonical Green kernel from endpoint solutions

On $I=(a,b)$ consider $\tau u=r^{-1}(-(pu')'+qu)$, where $1/p,q,r$ are real and locally integrable, $p,r>0$ almost everywhere, and $u,pu'$ are locally absolutely continuous for solutions. Let $A$ be a separated self-adjoint realization on $L^2(I,r\,dx)$: use a real separated boundary condition at each limit-circle endpoint and none at a limit-point endpoint. Here limit circle means that all solutions are square integrable near that endpoint at a nonreal spectral parameter. Write $R_A(z)=(A-zI)^{-1}$ for $z$ in the resolvent set.

There are nonzero solutions $u_a,u_b$ of $\tau u=zu$ square integrable near $a,b$, respectively, and satisfying the corresponding separated condition when imposed. With the bilinear modified Wronskian $W(f,g)=f(pg')-(pf')g$, the resolvent acts by integration against $r(y)\,dy$ with kernel

$$G(z,x,y)=\frac{u_a(z,\min(x,y))u_b(z,\max(x,y))}{W(u_b(z),u_a(z))}.$$

The denominator is the nonzero constant Wronskian at that parameter. The diagonal in the following tests uses this kernel, not an arbitrary representative of an integral operator.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Densely defined Hilbert operators and their adjoints](../../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Wronskian](../../../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/wronskian.md): for two solutions the ordinary alternating determinant is weighted by $p$ as in (9.5), interpreted through the quasi-derivatives.
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Expansion

Attach the construction of nonzero opposite-end solutions using compactly supported forcing and (9.10), followed by the density argument in the proof of Lemma 9.7, pp. 224–225.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=236), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.1, (9.1)–(9.7), pp. 217–218; §9.2, Theorem 9.6, (9.19)–(9.20), p. 223, Lemma 9.7, (9.27)–(9.29) and proof, pp. 224–225, and Theorem 9.9, p. 227.
