# Combinatorial 1-forms correspond to 1-dimensional observables

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$ and satisfying the
KL axioms for $D_k(V)$ and $\tilde D(m,n)$, with an openness notion as in the definition of manifolds. Assume moreover the integration axiom for entire functions.
Let $M$ be a manifold.

1. For a $1$-form $\omega$ on $M$ and neighbours $x\sim y$, $\int_{[x,y]}\omega=\omega(x,y)$, where
   $[x,y]:R\to M$ is the infinitesimal line segment.
2. The process assigning to a combinatorial $1$-form $\omega$ the observable $g\mapsto\int_g\omega$
   is a bijection between the $1$-forms on $M$ and the $1$-dimensional observables on $M$; its
   inverse sends an observable $\Omega$ to the form $\omega(x,y)=\Omega([x,y])$.

## Depends on

- [The integral of a form along a singular cube](integral-of-a-form-over-a-singular-cube.md)
- [Observables on a manifold](observable.md)
- [Infinitesimal parallelepipeda](../combinatorial-differential-forms/infinitesimal-parallelepipeda.md)
- [Cubical differential forms](../combinatorial-differential-forms/cubical-differential-form.md)

## Proof depends on

- [Forms pulled back along an infinitesimal parallelepipedum are constant](../combinatorial-differential-forms/forms-on-infinitesimal-parallelepipeda.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §3.3, Proposition 3.3.1 and Theorem 3.3.2. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
