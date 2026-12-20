# Abel’s identity for solutions of a scalar linear equation

Let $n\ge1$ and let $q_0,\ldots,q_{n-1}$ be continuous real functions on an open interval $I$. Suppose $u_1,\ldots,u_n\in C^n(I;\mathbb R)$ solve

$$
u^{(n)}+\sum_{j=0}^{n-1}q_j u^{(j)}=0,\qquad u^{(0)}=u.
$$

Write $W(t)=W(u_1,\ldots,u_n)(t)$ for their Wronskian. For any $s,t\in I$,

$$
W(t)=W(s)\exp\!\left(-\int_s^t q_{n-1}(v)\,dv\right).
$$

The solutions need not be independent.

## Depends on

- [Wronskian](wronskian.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Continuous differentiability on a set](../continuous-differentiability-on-a-set.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Expansion

Attach Lemma 3.11 for an arbitrary solution matrix on the interval, applied to the first-order system (3.104) whose trace is $-q_{n-1}$, §§3.4–3.5, pp. 83, 87–88.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=99), AMS Graduate Studies in Mathematics 140, §3.5, pp. 87–88, (3.102), (3.104)–(3.105) and (3.109)–(3.110); §3.4, p. 83, Lemma 3.11, (3.90)–(3.91).

## Related topics

- [Liouville's formula for the principal matrix solution](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/fundamental-matrix-liouville-det.md)
