# Integrals of forms over infinitesimal cubes

Let $\mathcal E$ be a topos and $R$ a commutative ring object satisfying the Kock–Lawvere axiom and,
with a preorder compatible with its ring structure, the integration axiom; write $I=[0,1]$. The integral of an $n$-form $\omega$ on $M$ along a finite $n$-cube $\sigma:I^n\to M$ is

$$
\int_\sigma\omega=\int_0^1\cdots\int_0^1\tilde\omega\bigl((h_1,\dots,h_n)\mapsto\sigma(t_1+h_1,\dots,t_n+h_n)\bigr)\,dt_1\cdots dt_n .
$$

An object $M$ has **property (E)** if, for every $n$, the restriction map
$M^{D_2^{\,n}}\to M^{D^n}$ along the inclusion $D\subseteq D_2=\{x\in R\mid x^3=0\}$ has a section.
Every $R^n$ has property (E), and so do all exponentials $M^N$ and all retracts of an object with
property (E). If $M$ has property (E), $(\gamma,h_1,\dots,h_n)$ is an infinitesimal $n$-cube on $M$ and
$\sigma=\gamma\circ\varphi:I^n\to M$ with $\varphi(t_1,\dots,t_n)=(h_1t_1,\dots,h_nt_n)$, then

$$
\int_\sigma\omega=\int_{(\gamma,h_1,\dots,h_n)}\omega=h_1\cdots h_n\cdot\tilde\omega(\gamma).
$$

## Depends on

- [The de Rham complex of an object](de-rham-complex.md)
- [The integration axiom](../../synthetic-calculus-and-integration/the-integration-axiom/integration-axiom.md)
- [Closed intervals of the line](../../synthetic-calculus-and-integration/the-integration-axiom/closed-interval.md)
- [The objects D_k, D(n) and D_k(n)](../../kock-lawvere-axiom/higher-order-infinitesimals-and-taylor-formulae/higher-order-infinitesimals.md)

## Proof depends on

## Sources

- I. Moerdijk and G. E. Reyes, *Models for Smooth Infinitesimal Analysis*, Springer, 1991,
  [doi:10.1007/978-1-4757-4143-8](https://doi.org/10.1007/978-1-4757-4143-8), §IV.1, the integral along finite cubes, 1.8 (property (E) and the Proposition stated
  there) and its proof.
