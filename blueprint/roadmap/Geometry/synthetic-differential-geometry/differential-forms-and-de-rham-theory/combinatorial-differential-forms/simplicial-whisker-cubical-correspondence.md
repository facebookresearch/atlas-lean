# Simplicial, whisker and cubical forms correspond

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$ and satisfying the
KL axioms for $D_k(V)$ and $\tilde D(m,n)$, with an openness notion as in the definition of manifolds.
Let $M$ be a manifold and $W$ a KL vector space.

1. Every simplicial differential $k$-form on $M$ extends uniquely to a whisker differential $k$-form.
2. A simplicial cochain $\omega:M_{\langle k\rangle}\to W$ is a simplicial differential form if and only
   if the cubical cochain $\hat\omega$ with $\hat\omega([x_0,\dots,x_k])=\omega(x_0,\dots,x_k)$ is a
   cubical differential form.
3. Consequently there are natural bijections between the simplicial, the whisker and the cubical
   $W$-valued $k$-forms on $M$, induced by the inclusion $M_{\langle k\rangle}\subseteq\mathrm{Wh}_k(M)$
   and by the bijection between infinitesimal simplices and infinitesimal parallelepipeda.

## Depends on

- [Simplicial differential forms](simplicial-differential-form.md)
- [Whisker differential forms](whisker-differential-form.md)
- [Cubical differential forms](cubical-differential-form.md)

## Proof depends on

- [Simplicial differential forms are alternating](simplicial-forms-are-alternating.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §3.1, Theorem 3.1.7 (and Remark 3.1.8), Proposition 3.1.9 and Theorem 3.1.10. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
