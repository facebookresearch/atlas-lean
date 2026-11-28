# Finite étale coverings of a connected scheme form a Galois category

Let $X$ be a connected scheme and $\bar x$ a geometric point of $X$. Write
$\mathrm{F\acute{E}t}_X$ for the category of finite étale morphisms $Y \to X$, with
$X$-morphisms, and $F_{\bar x}(Y)$ for the set of geometric points of $Y$ over $\bar x$.

1. The pair $(\mathrm{F\acute{E}t}_X, F_{\bar x})$ is a Galois category: $\mathrm{F\acute{E}t}_X$
   has finite limits and finite colimits, every object is a finite coproduct of connected objects,
   every set $F_{\bar x}(Y)$ is finite, and $F_{\bar x}$ is exact and reflects isomorphisms. Here an
   object is connected if it is not initial and every monomorphism into it is an isomorphism or has
   initial source; an object of $\mathrm{F\acute{E}t}_X$ is connected exactly when it is a connected
   scheme.
2. For any Galois category $(\mathcal{C}, F)$, the group $G = \operatorname{Aut}(F)$, with its
   profinite topology, acts continuously on each finite set $F(Y)$, and $F$ is an equivalence from
   $\mathcal{C}$ to the category of finite sets with a continuous action of $G$.

With $\pi_1(X, \bar x) = \operatorname{Aut}(F_{\bar x})$, the
[arithmetic fundamental group](../../not-yet-classified/etale-fibre-frobenius/arithmetic-fundamental-group.md),
1 and 2 give the classification of finite étale coverings in
[The étale fundamental group and first étale cohomology with finite coefficients](etale-fundamental-group-and-first-cohomology.md),
its item 1. Grothendieck proves both for $X$ locally noetherian, with the axioms (G 1) to (G 6) of
a Galois theory in place of the definition above; the Stacks Project treats any connected scheme.

## Expansion

This node is still to be broken down. A good expansion states and links:

- that $\mathrm{F\acute{E}t}_X$ has finite limits and finite colimits, computed in schemes over $X$,
  and that $F_{\bar x}$, the base change along $\bar x \to X$, is exact (Stacks Project, Lemma
  58.5.2);
- that a monomorphism in $\mathrm{F\acute{E}t}_X$ is an open and closed immersion, so that the
  connected objects are the connected schemes and every object is the coproduct of its connected
  components, and that $F_{\bar x}$ reflects isomorphisms because a finite étale morphism of degree 1
  is an isomorphism and the degree is locally constant on the connected target (the proof of Lemma
  58.5.5 there);
- the pro-representability of the fibre functor of a Galois category and the equivalence of 2
  (Stacks Project, Proposition 58.3.10; Grothendieck, SGA 1, V, Théorème 4.1).

## Depends on

- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-morphism-of-schemes.md), for
  finite étale coverings
- [Arithmetic Fundamental Group](../../not-yet-classified/etale-fibre-frobenius/arithmetic-fundamental-group.md),
  for $\operatorname{Aut}(F_{\bar x})$
- [Fibre Automorphism Topology](../../not-yet-classified/etale-fibre-frobenius/fibre-automorphism-topology.md),
  for the profinite topology on $\operatorname{Aut}(F_{\bar x})$, given by its action on the fibres

## Sources

- The Stacks Project, Tag 0BMY (Definition 58.3.6, Galois categories),
  <https://stacks.math.columbia.edu/tag/0BMY>; Tag 0BN4 (Proposition 58.3.10),
  <https://stacks.math.columbia.edu/tag/0BN4>; Tag 0BN9 (Lemma 58.5.2),
  <https://stacks.math.columbia.edu/tag/0BN9>; Tag 0BNB (Lemma 58.5.5) and its proof,
  <https://stacks.math.columbia.edu/tag/0BNB>; Tag 0BNC (Definition 58.6.1),
  <https://stacks.math.columbia.edu/tag/0BNC>.
- A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in
  Mathematics 224, Springer, 1971; read in the annotated edition of the Société Mathématique de
  France (Documents Mathématiques 3, 2003), arXiv:math/0206203v2, whose page numbers are given:
  Exposé V, the axioms (G 1) to (G 6) at the start of §4, p. 98, Théorème 4.1, p. 104, Corollaire
  5.4, p. 106, and §7, pp. 115–116 (the case of a connected locally noetherian scheme, the
  connectedness of a covering as the transitivity of $\pi_1$ on its fibre, and the change of base
  point).
- J. S. Milne, *Lectures on Étale Cohomology*, course notes, version 2.21 (2013),
  <https://www.jmilne.org/math/CourseNotes/LEC.pdf>: §3, Theorem 3.1, p. 27, a survey statement.
