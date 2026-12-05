# The integral of a form along a singular cube

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$ and satisfying the
KL axioms for $D_k(V)$ and $\tilde D(m,n)$, with an openness notion as in the definition of manifolds. Assume moreover the integration axiom for entire functions.
Every $R$-valued $k$-form $\theta$ on $R^k$ is $\tilde\theta\cdot\mathrm{Vol}$ for a unique
$\tilde\theta:R^k\to R$; put

$$
\int_{[0,1]\times\dots\times[0,1]}\theta:=\int_0^1\cdots\int_0^1\tilde\theta(t_1,\dots,t_k)\,dt_k\cdots dt_1
$$

by iterated scalar integrals. For a cubical $R$-valued $k$-form $\omega$ on a manifold $M$ and a
singular $k$-cube $g:R^k\to M$, the **integral of $\omega$ along $g$** is
$\int_g\omega:=\int_{[0,1]\times\dots\times[0,1]}g^*(\omega)$, extended linearly to $k$-chains.

## Depends on

- [Top-degree forms on open subsets of R^k](../combinatorial-differential-forms/forms-on-open-subsets-of-r-k.md)
- [The volume form on R^k](../combinatorial-differential-forms/volume-form.md)
- [The product of a combinatorial form with a function](../combinatorial-differential-forms/product-of-a-form-with-a-function.md)
- [Cubical differential forms](../combinatorial-differential-forms/cubical-differential-form.md)
- [Singular cubes and their boundary](../combinatorial-differential-forms/singular-cubes.md)
- [Pullbacks of combinatorial forms](../combinatorial-differential-forms/pullbacks-of-combinatorial-forms.md)
- [The integration axiom for entire functions](../../synthetic-calculus-and-integration/the-integration-axiom/integration-axiom-for-entire-functions.md)
- [Rules for scalar integrals of entire functions](../../synthetic-calculus-and-integration/the-integration-axiom/scalar-integrals.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §3.3, \"Higher surface integrals\" and (3.3.13). [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
