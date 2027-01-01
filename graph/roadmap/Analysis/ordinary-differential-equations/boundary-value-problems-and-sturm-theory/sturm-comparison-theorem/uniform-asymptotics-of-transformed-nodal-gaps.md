# Uniform asymptotics of transformed nodal gaps

Fix a real continuous function $Q$ on $[0,1]$. Consider nonzero real Dirichlet solutions $w_n\in C^2[0,1]$ of $-w_n''+Qw_n=\Lambda_n w_n$, with $\Lambda_n\in\mathbb R$, along any sequence of gap counts $n\to\infty$. Write $0=y_{n,0}<\cdots<y_{n,n}=1$ for the complete zero lists, $\ell_{n,j}=y_{n,j+1}-y_{n,j}$ and $\bar Q=\int_0^1 Q(t)\,dt$. Then $\Lambda_n-\pi^2n^2\to\bar Q$ and

$$
\max_{0\le j<n}\ \sup_{t\in[y_{n,j},y_{n,j+1}]}
\left|2\pi^2n^2(n\ell_{n,j}-1)-(Q(t)-\bar Q)\right|\to0.
$$

The maximum includes the two boundary gaps. No rate of continuity of $Q$ is prescribed.

## Depends on

- [Regular Sturm–Liouville equation](../sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/regular-equation.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [A sine test on each nodal gap](sine-test-on-a-nodal-gap.md)
- [Taylor's theorem with the Lagrange remainder](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)
- [Continuity on a compact uniform space implies uniform continuity](../../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md)

## Expansion

Bound the Taylor remainder uniformly in the gap index. Compare the average of the cell values with the integral using the actual gap lengths.

## Sources

Derived here.
