# Sufficient cohesion is stable under slicing

Let $p:\mathcal E\to\mathcal S$ be a stably pre-cohesive geometric morphism of elementary
toposes. If $p$ is sufficiently cohesive, every slice
$p/B:\mathcal E/p^*B\to\mathcal S/B$ is sufficiently cohesive.

In detail, if $\Omega$ is the subobject classifier of $\mathcal E$, that of
$\mathcal E/p^*B$ is the projection $\Omega\times p^*B\to p^*B$.
Finite-product preservation by $p_!$ sends this under $(p/B)_!$ to an object isomorphic to
$1$ in $\mathcal S/B$ when $p_!\Omega\cong1$.

Stable pre-cohesion ensures that the sufficient-cohesion criterion applies in each slice.
No Continuity or De Morgan hypothesis is required.

## Depends on

- [Slice adjoint string of a local essential morphism](codiscreteness-refinements/local-essential-slice-adjoint-string.md)
- [Stably pre-cohesive geometric morphisms](stably-pre-cohesive.md)
- [Sufficiently cohesive category](../categories-of-cohesion/sufficient-cohesion.md)

## Proof depends on

- [Sufficient cohesion and connectedness of the truth-value object](../categories-of-cohesion/sufficient-cohesion-of-a-topos.md)
- [Stable pre-cohesion and pullbacks over discrete bases](stable-pre-cohesion-characterizations.md)

## Sources

- F. W. Lawvere and M. Menni, *Internal choice holds in the discrete part of any cohesive
  topos satisfying stable connected codiscreteness*, Theory and Applications of Categories 30
  (2015), 909–932, Lemma 5.8 and Corollary 5.9.
  [Paper](https://tac.mta.ca/tac/volumes/30/26/30-26.pdf).
