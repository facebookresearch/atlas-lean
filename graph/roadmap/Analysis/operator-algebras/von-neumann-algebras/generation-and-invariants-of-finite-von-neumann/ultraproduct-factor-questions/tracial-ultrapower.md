# Tracial ultrapower of a von Neumann algebra

Let $N$ be a von Neumann algebra with a faithful normal tracial state $\tau$, and let $\mathcal U$ be a nonprincipal ultrafilter on $\mathbb N$. Write $\|x\|$ for the operator norm and $\|x\|_{2,\tau}=\tau(x^*x)^{1/2}$ for the trace $2$-norm of $x\in N$.

The **tracial ultrapower** $N^{\mathcal U}$ is the quotient of the algebra of operator-norm-bounded sequences, with coordinatewise operations and adjoint, by the ideal of sequences whose trace $2$-norm tends to zero along $\mathcal U$:

$$
\begin{aligned}
\ell^\infty(\mathbb N,N)&=\{(x_n)\in N^{\mathbb N}:\sup_n\|x_n\|<\infty\},\\
\mathcal I_{\mathcal U}&=\{(x_n)\in\ell^\infty(\mathbb N,N):\lim_{n\to\mathcal U}\|x_n\|_{2,\tau}=0\},\\
N^{\mathcal U}&=\ell^\infty(\mathbb N,N)/\mathcal I_{\mathcal U}.
\end{aligned}
$$

Write $[(x_n)]$ for the class of a bounded sequence. The induced trace $\tau_{\mathcal U}$ and the diagonal embedding $\Delta:N\to N^{\mathcal U}$ are given by

$$
\tau_{\mathcal U}([(x_n)])=\lim_{n\to\mathcal U}\tau(x_n),
\qquad \Delta(x)=[(x)_{n\in\mathbb N}].
$$

## Depends on

- [Concrete von Neumann algebras](../../concrete-von-neumann-algebras/a-star-subalgebra-equal-to-its-double-commutant.md)
- [Tracial states and the trace $2$-norm](../../../../../QuantumInformation/quantum-foundations/undecidable-problems-for-nonlocal-games/entangled-constraint-satisfaction-games/tracial-von-neumann-algebras.md) (without the separability restriction on the Hilbert space)
- [Ultrafilters](../../../../../Order/filters/filter-bases/ultrafilters/ultrafilters.md)
- [Tracial-ultraproduct conventions](tracial-ultraproduct-conventions.md)

## Proof depends on

None.

## Expansion

Separate the bounded sequence algebra, its two-sided $*$-ideal of trace $2$-norm null sequences and the descent of the trace to the quotient.

## Sources

For definitions and conventions only:

- Srivatsav Kunnawalkam Elayavalli, [50 Open Problems: Ultraproduct II$_1$ factors, v3](https://arxiv.org/abs/2511.20377v3), opening conventions and the definitions surrounding the problems (2026-08-25).
- Farah, Hart and Sherman, [Model theory of operator algebras III: elementary equivalence and II$_1$ factors](https://doi.org/10.1112/blms/bdu012), Bulletin of the London Mathematical Society 46 (2014), 609–628. Version read: [arXiv:1111.0998v1](https://arxiv.org/abs/1111.0998v1), Sections 2.2–2.3 for the two ultrapowers and theories. The section numbers refer to that manuscript.
