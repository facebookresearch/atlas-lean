# Reduction of strong convergence to compactly supported cutoffs

Let $A$ be self-adjoint on a complex Hilbert space $H$, and for each positive integer $n$ let $A_n$ be self-adjoint on a closed subspace $H_n\subseteq H$ with orthogonal projection $Q_n$ onto $H_n$. Set $\Sigma=\sigma(A)\cup\bigcup_{n\ge1}\sigma(A_n)$ and let $f:\Sigma\to\mathbb C$ be bounded and continuous in the subspace topology. For each positive integer $m$, let $\chi_m:\mathbb R\to[0,1]$ be continuous, equal to $1$ on $[-m,m]$, and zero outside some bounded interval. Use the bounded spectral calculus on each operator’s spectrum, restricting $\chi_m$ to $\Sigma$ when forming the pointwise product $f\chi_m$. Fix $x\in H$, and suppose that for each fixed $m$, as $n\to\infty$,

$$\chi_m(A_n)Q_nx\longrightarrow\chi_m(A)x,\qquad (f\chi_m)(A_n)Q_nx\longrightarrow(f\chi_m)(A)x$$

in the norm of $H$, identifying vectors in $H_n$ with their images in $H$. Then $f(A_n)Q_nx\to f(A)x$ in the norm of $H$.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Spectral integration against a projection-valued measure](../../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, 2nd ed., American Mathematical Society, Graduate Studies in Mathematics 157 (2014), §6.6, proof of Theorem 6.31, pp. 179–180, cutoff estimate; §3.1, Theorem 3.1, pp. 102–103, bounded pointwise convergence.
