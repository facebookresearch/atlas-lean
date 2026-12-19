# A normalized interior bound for smooth nondivergence solutions

Fix $n\ge2$ and $0<c_0\le C_0$. Let $A(x)$ be a measurable real symmetric matrix on $\mathbb R^n$ with

$$c_0 |\xi|^2\le \xi^{\mathsf T}A(x)\xi\le C_0 |\xi|^2$$

for every $x,\xi\in\mathbb R^n$. Write $B_s=B_s(z)$ for the open ball of radius $s$ about $z$ and put $Lu=\operatorname{tr}(A D^2u)$. There are no first-order or zeroth-order terms.

There are constants $0<\delta<1$ and $K>0$, depending only on $n,c_0,C_0$, with the following property. For any center $z$, any $R>0$ and any smooth nonnegative solution of $Lu=0$ in $B_{7R}$,

$$\inf_{B_{\delta R}}u\le1\quad\Longrightarrow\quad\sup_{B_{\delta R/4}}u\le K.$$

## Depends on

- [Nondivergence-form second-order uniformly elliptic operator](nondivergence-uniformly-elliptic-operator.md): set the lower-order coefficients to zero. The opposite overall sign gives the same homogeneous equation.
- [Measurable function](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md): measurability of the coefficient field.
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): smooth means $C^\infty$ on the open ball.

## Proof depends on

- [The geometric series of a real ratio r with |r| < 1 sums to 1/(1 − r)](../../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md): choose the starting level so the sum of the later step lengths is at most $\delta R/4$.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../Topology/metric-spaces/heine-borel.md): the closed ball of radius $\delta R/2$ is compact and lies inside $B_{7R}$.
- [The continuous image of a compact space is compact](../../../../../Topology/compactness/compact-image.md): the continuous solution is bounded on that closed ball, ruling out geometric growth there.

## Expansion

Attach the distribution estimate of Lemma 6.4 and the growth step of Lemma 7.1. Starting from a sufficiently high value, iterate that step within the closed ball of radius $\delta R/2$. Control the distances by the geometric tail in (7.7) while the values grow as in (7.8).

## Sources

- Xavier Cabré, [*Nondivergent elliptic equations on manifolds with nonnegative curvature*](https://web.mat.upc.edu/xavier.cabre/docs/curzercopy.pdf), *Communications on Pure and Applied Mathematics* 50 (1997), 623–665, author’s copy, §2, (2.1)–(2.2), p. 4, and §7, Lemma 7.2 and proof, pp. 26–27, specialized to Euclidean space and $f=0$. Here $\delta$ denotes the constant $\lambda$ of Lemma 6.4, p. 20. The growth step is Lemma 7.1, pp. 24–26.
