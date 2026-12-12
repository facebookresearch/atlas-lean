# Jeffs morphisms of neural codes and the poset of code minors

Morphisms of neural codes, maps whose preimages of trunks are trunks, preserve convexity and do not increase embedding dimension; ordering codes by images of restrictions gives a poset in which convex codes form a down-set with infinitely many minimal obstructions.

Let $\mathcal C$ be a code on $[n]$, viewed as a set of codewords $c \subseteq [n]$. For $\sigma \subseteq [n]$ the trunk is $\mathrm{Tk}_{\mathcal C}(\sigma) = \{c \in \mathcal C : \sigma \subseteq c\}$. A map $f : \mathcal C \to \mathcal D$ between codes is a morphism if the preimage of every trunk of $\mathcal D$ is a trunk of $\mathcal C$. A code $\mathcal D$ is a minor of $\mathcal C$ if it is the image of a restriction of $\mathcal C$ under a surjective morphism. Convexity means realizability by convex open sets in some $\mathbb{R}^d$, with minimal dimension $\operatorname{odim}(\mathcal C)$.

**Theorem (Jeffs, 2020).** Under the hypotheses above, if $f : \mathcal C \to \mathcal D$ is a surjective morphism and $\mathcal C$ is open convex, then $\mathcal D$ is open convex and

$$
\operatorname{odim}(\mathcal D) \le \operatorname{odim}(\mathcal C) ;
$$

the minor relation is a partial order on isomorphism classes of codes, the class of open convex codes is closed under taking minors, and there are infinitely many minimally non-convex codes, so open convexity is not characterized by finitely many forbidden minors.

## Depends on

None.

## Proof depends on

- [Convex and good-cover neural codes](../../../../Combinatorics/polytopes-simplicial-complexes/convex-and-good-cover-neural-codes/convex-and-good-cover-codes.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Trunks of a code and morphisms of codes; restriction and minors.
2. Preservation of convex realizations and embedding dimension under morphisms.
3. The minor poset, closure of convex codes and an infinite family of minimal obstructions.

## Sources

- [R. A. Jeffs, *Morphisms of neural codes*, SIAM J. Appl. Algebra Geom. 4 (2020), 99-122](https://doi.org/10.1137/18m1205509)
