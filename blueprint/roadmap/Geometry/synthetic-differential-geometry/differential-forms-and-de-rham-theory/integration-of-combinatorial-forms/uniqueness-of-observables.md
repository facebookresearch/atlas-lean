# Observables are the integrals of forms

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$ and satisfying the
KL axioms for $D_k(V)$ and $\tilde D(m,n)$, with an openness notion as in the definition of manifolds. Assume moreover the integration axiom for entire functions.
Let $M$ be a manifold.

1. A $k$-dimensional observable on $M$ that vanishes on all infinitesimal $k$-dimensional
   parallelepipeda is $0$.
2. Every $k$-dimensional observable $F$ on $M$ is $g\mapsto\int_g\omega$ for a unique cubical $k$-form
   $\omega$, namely $\omega([x_0,\dots,x_k])=F([x_0,\dots,x_k])$; so $\omega\mapsto\int\omega$ is a
   bijection between cubical $k$-forms and $k$-dimensional observables on $M$.

## Depends on

- [Observables on a manifold](observable.md)
- [The integral of a form along a singular cube](integral-of-a-form-over-a-singular-cube.md)
- [Cubical differential forms](../combinatorial-differential-forms/cubical-differential-form.md)
- [Infinitesimal parallelepipeda](../combinatorial-differential-forms/infinitesimal-parallelepipeda.md)

## Proof depends on

- [Integrals of forms are observables](integrals-of-forms-are-observables.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §3.4, Theorem 3.4.1 (with Lemmas 3.4.2–3.4.3) and Theorem 3.4.4. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
