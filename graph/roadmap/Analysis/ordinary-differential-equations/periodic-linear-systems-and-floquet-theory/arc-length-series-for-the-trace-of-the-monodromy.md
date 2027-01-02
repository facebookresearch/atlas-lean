# For a nonnegative periodic locally integrable potential, the trace of the monodromy of $y''=qy$ is $2$ plus the series of integrals of products of circle arc lengths

Let $L>0$ and let $q:\mathbb R\to\mathbb R$ be $L$-periodic and locally integrable. Solutions of $y''=qy$ are functions with $y$ and $y'$ locally absolutely continuous and the equation holding almost everywhere. Let $A_q$ be the matrix mapping $(y(0),y'(0))$ to $(y(L),y'(L))$ for every solution, and write $D(q)=\operatorname{tr}A_q$. Assume $q\ge0$ almost everywhere and let $\mu$ be the measure $q\,dx$ on the circle $\mathbb R/L\mathbb Z$. For $k\ge1$ and points $x_1,\dots,x_k$ of the circle $\mathbb R/L\mathbb Z$, let $P_k(x_1,\dots,x_k)$ be the product of the lengths of the $k$ arcs into which the points cut the circle, with $P_k=0$ when two points coincide; thus $P_1=L$ and $P_2(x,y)=d(x,y)(L-d(x,y))$, where $d(x,y)=\min_{j\in\mathbb Z}|x-y+jL|$.

**Lemma.** Each $P_k$ is continuous, symmetric and bounded by $(L/k)^k$, and

$$
D(q)=2+\sum_{k\ge1}\frac1{k!}\int_{(\mathbb R/L\mathbb Z)^k}P_k\,d\mu^{\otimes k},
$$

where the $k=1$ term is $LM$ with $M=\int_0^Lq$ and the series converges.

## Depends on

- [Floquet monodromy matrix and discriminant of a one-dimensional periodic Schrödinger equation](../../../Physics/quantum-mechanics/electronic-models-in-solids/bloch-and-floquet-band-theory/periodic-schrodinger-floquet-monodromy.md), with $a=L$, $E=0$, $V=q$ and $\hbar^2/(2m)=1$, for the matrix $A_q$ and its trace.
- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../../harmonic-analysis/fourier-series/fourier-coefficients/convolutions-and-translates-on-the-circle/t.md), rescaled to length $L$.

## Proof depends on

- [Sturm–Liouville initial data at an interior point](../boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/boundary-data-for-sturm-liouville-operators/initial-data-at-an-interior-point.md), for uniqueness of the solution with given Cauchy data.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md), for uniform convergence of the iterated Volterra series.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md), for exchanging the integral with the sum of the iterated Volterra series.
- The indefinite integral of an integrable function on an interval is absolutely continuous (plain text).
- [Almost-everywhere differentiation of an indefinite integral](../../../MeasureTheory/differentiation-of-measures/real-line-differentiation/ae-has-deriv-at-integral-iic.md), for the almost-everywhere derivative of an indefinite integral.
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md), for symmetrizing integrals over ordered tuples of points.
- The arithmetic–geometric mean inequality (plain text; Mathlib, `Real.geom_mean_le_arith_mean_weighted`).

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
