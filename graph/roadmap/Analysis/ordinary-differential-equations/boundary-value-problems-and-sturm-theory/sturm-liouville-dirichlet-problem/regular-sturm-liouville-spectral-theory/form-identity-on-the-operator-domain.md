# The quadratic form of a regular Sturm–Liouville operator on its domain

Let $L$ be a [regular Sturm–Liouville operator](separated-boundary-operator.md) on $[a,b]$ with coefficients $p,q,r$ and boundary angles $\alpha,\beta\in[0,\pi)$, and let $Q$ be its [quadratic form](quadratic-form-and-form-domain.md) on the form domain $\mathcal Q(L)$. Then:

1. $D(L)\subseteq\mathcal Q(L)$;
2. $Q(g,f)=\overline{Q(f,g)}$ for all $f,g\in\mathcal Q(L)$;
3. $Q(f,g)=\langle f,Lg\rangle_r$ for all $f\in\mathcal Q(L)$ and $g\in D(L)$.

In particular $\langle f,Lg\rangle_r=\langle Lf,g\rangle_r$ for all $f,g\in D(L)$, and $\langle f,Lf\rangle_r=Q(f)$ is real for every $f\in D(L)$.

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](separated-boundary-operator.md)
- [Quadratic form and form domain of a regular Sturm–Liouville operator](quadratic-form-and-form-domain.md)

## Expansion

A good expansion integrates by parts on each piece of a partition adapted to $f$ and checks the boundary terms at $a$ and at $b$ separately for a zero and for a nonzero angle.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS, Graduate Studies in Mathematics 140, author-hosted version <https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf>, §5.4, (5.73), p. 161 (not read; unverified), for the identity. The proof is derived here.
