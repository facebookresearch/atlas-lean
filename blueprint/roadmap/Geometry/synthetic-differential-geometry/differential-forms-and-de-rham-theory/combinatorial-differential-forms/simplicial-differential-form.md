# Simplicial, whisker and cubical differential forms

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$ and satisfying the
KL axioms for $D_k(V)$ and $\tilde D(m,n)$, with an openness notion as in the definition of manifolds. Let $M$ be a manifold and $W$ a KL vector space.

- A **simplicial differential $k$-form** on $M$ with values in $W$ is a map
  $\omega:M_{\langle k\rangle}\to W$ with $\omega(x_0,\dots,x_k)=0$ whenever two of the $x_i$ are
  equal.
- A **whisker differential $k$-form** is a law $\omega$ assigning to every infinitesimal $k$-whisker
  $(x_0,\dots,x_k)$ an element of $W$ that is $S_k$-alternating,
  $\omega(x_0,x_{s(1)},\dots,x_{s(k)})=\mathrm{sign}(s)\,\omega(x_0,\dots,x_k)$, and vanishes if
  $x_i=x_0$ for some $i\geq1$.
- A **cubical differential $k$-form** is a cubical cochain $\omega:M_{[k]}\to W$ that vanishes on
  degenerate infinitesimal parallelepipeda.

A map $f:N\to M$ of manifolds pulls each kind of form back: $f^*(\omega)(x_0,\dots,x_k)=
\omega(f(x_0),\dots,f(x_k))$, and similarly on parallelepipeda.

## Depends on

- [The infinitesimal simplicial and cubical complexes of a manifold](infinitesimal-simplices.md)
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §3.1, Definitions 3.1.1 and 3.1.2, the normalization of cubical forms, and the
  contravariant functoriality of forms. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
