# Weak Dirichlet-to-Neumann map for scalar conductivities

**Definition (Astala and Päivärinta, Section 1, (1.1)–(1.3), pp. 265–266; Section 2, opening paragraph, p. 271).** Let $\Omega\subset\mathbb R^n$ be a bounded domain with connected complement and let $\sigma:\Omega\to(0,\infty)$ be measurable and bounded away from zero and infinity. Put $X=H^1(\Omega)/H_0^1(\Omega)=H^{1/2}(\partial\Omega)$ and write $H^{-1/2}(\partial\Omega)=X^*$ for its continuous dual. For $\varphi\in X$, let $u_\varphi$ be the unique $H^1(\Omega)$ solution of $\nabla\cdot(\sigma\nabla u_\varphi)=0$ with quotient class $\varphi$.

The Dirichlet-to-Neumann map is the bounded operator $\Lambda_\sigma:X\to X^*$ specified by

$$
\langle\Lambda_\sigma\varphi,\eta\rangle
=\int_\Omega \sigma\,\nabla u_\varphi\cdot\nabla v\,dx,
\qquad \eta\in X,
$$

where the brackets denote evaluation on $\eta$, $v\in H^1(\Omega)$ is any representative of $\eta$, and $dx$ denotes Lebesgue measure. The pairing gives the boundary flux without requiring a pointwise normal derivative.

## Depends on

- [Sobolev boundary trace space as a quotient](sobolev-boundary-trace-quotient.md)
- [Unique solvability of the scalar conductivity Dirichlet problem](scalar-conductivity-dirichlet-well-posedness.md)

## Sources

- K. Astala and L. Päivärinta, "Calderón's inverse conductivity problem in the plane", Annals of Mathematics 163 (2006), no. 1, 265–299, Section 1, (1.1)–(1.3), pp. 265–266, and Section 2, opening paragraph, p. 271, <https://annals.math.princeton.edu/2006/163-1/p05>.
