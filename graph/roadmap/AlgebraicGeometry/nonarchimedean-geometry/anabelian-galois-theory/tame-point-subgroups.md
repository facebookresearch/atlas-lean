# Tame fundamental groups and point subgroups of affine curves

Let $U=C\setminus S$ be a smooth geometrically connected affine hyperbolic curve over a field
$k$, with $C$ smooth and proper and $S$ a nonempty finite étale divisor. Fix a geometric generic
point. The **tame fundamental group** $\Pi_U^t=\pi_1^t(C,S)$ is the quotient of the étale
fundamental group for finite étale covers of $U$ whose extensions by normalization over $C$ are
at most tamely ramified along $S$. Write $G_k$ for the absolute Galois group of $k$ and
$\Delta_U^t$ for the kernel of the projection $\Pi_U^t\to G_k$.

For finite $k$, write $K=k(C)$ and use the extension of $K$ in a fixed separable closure
corresponding to $\Pi_U^t$. Let $\widetilde C_U$ be the normalization of $C$ in that extension.
For a closed point $z$ of $\widetilde C_U$, its **decomposition group** $D_z$ is its stabilizer
in $\Pi_U^t$; its **inertia group** $I_z$ is the kernel of the action of $D_z$ on the residue
field at $z$. A lift of a point of $S$ is called a cusp of this cover.

For two such curves $U/k$ and $V/l$ over finite fields, an isomorphism of profinite groups
$\Pi_U^t\to\Pi_V^t$ **preserves Frobenius** if it takes $\Delta_U^t$ onto $\Delta_V^t$ and
its map on the quotients sends the $|k|$-power Frobenius of $G_k$ to the $|l|$-power Frobenius
of $G_l$.

## Depends on

- [Hyperbolic curves](hyperbolic-curves-and-isomorphism-conjecture.md)
- [The étale fundamental group and finite étale covers](../../grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/etale-fundamental-group-and-first-cohomology.md)
- [The homotopy exact sequence](homotopy-exact-sequence-for-etale-fundamental-group.md)
- [Tame ramification at a prime](../../../RingTheory/ramification/tame-and-wild-ramification/is-tamely-ramified-at.md)

## Proof depends on

None.

## Expansion

Separate the quotient for tame covers from the construction of the normalization and its action
on points and residue fields. Keep the geometric kernel and the Frobenius in the quotient distinct.

## Sources

- Jakob Stix, [*Affine anabelian curves in positive characteristic*](https://arxiv.org/abs/math/0206188v1),
  Compositio Mathematica 134 (2002), §3, Definition 3.1 and the paragraphs on tame groups and
  Galois extensions (author's version, p. 4).
- Mohamed Saïdi and Akio Tamagawa, [*A Prime-to-$p$ Version of Grothendieck’s Anabelian Conjecture for Hyperbolic Curves over Finite Fields of Characteristic $p>0$*](https://ems.press/journals/prims/articles/2128),
  Publ. RIMS 45 (2009), §1, pp. 140–141 and Definition 1.13, p. 149, with the set of primes equal
  to all primes.
