# Morphisms of torsors and trivial torsors

Let $(\mathcal{C}, J)$ be a site, $R$ a ring and $M$ a sheaf of $R$-modules on $\mathcal{C}$.

1. Every morphism of $M$-torsors is an isomorphism.
2. Suppose that the sheaves of sets underlying sheaves of $R$-modules on $(\mathcal{C}, J)$ are
   sheaves (the forgetful functor from $R$-modules to sets preserves the sheaf condition for $J$).
   Then an $M$-torsor $P$ is isomorphic to the trivial torsor exactly when $P$ has a global section,
   an element of the limit of the sets $P(U)$ over $\mathcal{C}$.

A morphism $f \colon P \to P'$ is injective on sections, since $f(p \cdot m) = f(p) \cdot m$ and
the action on $P'(U)$ is free, and it is locally surjective, since both torsors are locally
nonempty and the action on $P'(U)$ is transitive; so it is an isomorphism of sheaves. A global
section $s$ gives the morphism $m \mapsto s \cdot m$ from the trivial torsor to $P$.

## Depends on

- [Sheaf Torsor](../../../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/torsors-under-a-sheaf-of-modules/sheaf-torsor.md), for $M$-torsors
- [Hom](../../../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/torsors-under-a-sheaf-of-modules/hom.md), for their morphisms
- [Trivial](../../../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/torsors-under-a-sheaf-of-modules/trivial.md), for the trivial torsor

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Definition 21.4.1 (Tag 03AH) and the remark after it ("a morphism of torsors is automatically an
  isomorphism"); Lemma 21.4.2 (Tag 03AI), a $\mathcal{G}$-torsor is trivial exactly when
  $\Gamma(\mathcal{C}, \mathcal{F})$ is nonempty.
