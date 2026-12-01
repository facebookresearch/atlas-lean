# Finite étale coverings of a connected scheme form a Galois category

Let $X$ be a connected scheme and $\bar x$ a geometric point of $X$. Write
$\mathrm{F\acute{E}t}_X$ for the category of finite étale morphisms $Y \to X$, with
$X$-morphisms, and $F_{\bar x}(Y)$ for the set of geometric points of $Y$ over $\bar x$.

1. The pair $(\mathrm{F\acute{E}t}_X, F_{\bar x})$ satisfies the axioms (G 1) to (G 6) of a Galois
   category: $\mathrm{F\acute{E}t}_X$ has a terminal object and fibre products (G 1), and finite
   coproducts and quotients of objects by finite groups of automorphisms (G 2); every morphism of
   $\mathrm{F\acute{E}t}_X$ is an epimorphism followed by a monomorphism, and every monomorphism is an
   isomorphism onto a direct summand of its target (G 3); $F_{\bar x}$ takes the terminal object to
   a one-point set and commutes with fibre products (G 4), commutes with finite coproducts and with
   quotients by finite groups of automorphisms and takes epimorphisms to surjections (G 5), and
   reflects isomorphisms (G 6). So $\mathrm{F\acute{E}t}_X$ and $F_{\bar x}$ satisfy Mathlib's
   `CategoryTheory.PreGaloisCategory` and `CategoryTheory.PreGaloisCategory.FiberFunctor`, which
   state these axioms without the factorization in (G 3). An object is connected if it is not
   initial and every monomorphism into it is an isomorphism or has initial source; an object of
   $\mathrm{F\acute{E}t}_X$ is connected exactly when it is a connected scheme.
2. For a category $\mathcal{C}$ and a functor $F$ from $\mathcal{C}$ to finite sets satisfying
   (G 1) to (G 6), the group $G = \operatorname{Aut}(F)$, with its profinite topology, acts
   continuously on each finite set $F(Y)$, and $Y \mapsto F(Y)$, with this action, is an
   equivalence from $\mathcal{C}$ to the category of finite sets with a continuous action of $G$.

With $\pi_1(X, \bar x) = \operatorname{Aut}(F_{\bar x})$, the
[arithmetic fundamental group](../../not-yet-classified/etale-fibre-frobenius/arithmetic-fundamental-group.md),
1 and 2 give the classification of finite étale coverings in
[The étale fundamental group and first étale cohomology with finite coefficients](etale-fundamental-group-and-first-cohomology.md),
its item 1. The axioms are Lenstra's form of Grothendieck's, which does not mention strict
epimorphisms; Grothendieck checks his for $X$ locally noetherian, and Lenstra checks his for any
connected scheme. The Stacks Project proves the forms of 1 and 2 for its own definition of a Galois
category, for any connected scheme.

In Mathlib, 2 is the functor `CategoryTheory.PreGaloisCategory.functorToContAction`, from
$\mathcal{C}$ to the finite sets with a continuous action of $\operatorname{Aut}(F)$, with its
`IsEquivalence` instance, tagged with Stacks Tag 0BN4, for a `GaloisCategory`
$\mathcal{C}$, a `PreGaloisCategory` that has a fibre functor, and a `FiberFunctor` $F$; the
topology of $\operatorname{Aut}(F)$, compact and totally disconnected, and the continuity of its
action on each fibre, `CategoryTheory.PreGaloisCategory.continuousSMul_aut_fiber`, are in
`Mathlib/CategoryTheory/Galois/Topology.lean`. With 1, they give 2 for
$(\mathrm{F\acute{E}t}_X, F_{\bar x})$.

## Expansion

This node is still to be broken down. A good expansion states and links:

- (G 1), (G 2), (G 4) and (G 5): fibre products and finite coproducts in $\mathrm{F\acute{E}t}_X$,
  computed in schemes over $X$, and quotients by finite groups of automorphisms; and the base change
  $F_{\bar x}$ along $\bar x \to X$, which commutes with them and takes epimorphisms to surjections
  (Lenstra, 5.22 and 5.23; the Stacks Project, Lemma 58.5.2, for finite limits and finite colimits
  and the exactness of $F_{\bar x}$);
- (G 3), (G 6) and the connected objects: a morphism of finite étale coverings is a surjection onto
  an open and closed subscheme of its target followed by the inclusion, and a monomorphism is an
  isomorphism onto an open and closed subscheme, so that the connected objects are the connected
  schemes and every object is the coproduct of its connected components; and $F_{\bar x}$ reflects
  isomorphisms because a finite étale morphism of degree 1 is an isomorphism and the degree is
  locally constant on the connected target (Lenstra, 5.22 and 5.23; the proof of Lemma 58.5.5 of the
  Stacks Project);
- for 2, a Mathlib-credited page for the equivalence, the `IsEquivalence` instance of
  `CategoryTheory.PreGaloisCategory.functorToContAction`, with the topology of
  $\operatorname{Aut}(F)$ and its continuous action on the fibres from
  `Mathlib/CategoryTheory/Galois/Topology.lean`, in place of a new proof of the Stacks Project's
  Proposition 58.3.10 or of SGA 1, V, Théorème 4.1; Mathlib's pro-representability of a fibre
  functor is `CategoryTheory.PreGaloisCategory.PointedGaloisObject.isColimit`, in
  `Mathlib/CategoryTheory/Galois/Prorepresentability.lean`.

## Depends on

- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-morphism-of-schemes.md), for
  finite étale coverings
- [Arithmetic Fundamental Group](../../not-yet-classified/etale-fibre-frobenius/arithmetic-fundamental-group.md),
  for $\operatorname{Aut}(F_{\bar x})$
- [Fibre Automorphism Topology](../../not-yet-classified/etale-fibre-frobenius/fibre-automorphism-topology.md),
  for the profinite topology on $\operatorname{Aut}(F_{\bar x})$, given by its action on the fibres

## Sources

- H. W. Lenstra, *Galois theory for schemes*, electronic third edition (2008),
  <https://websites.math.leidenuniv.nl/algebra/GSchemes.pdf>: Definition 3.1, the axioms (G1) to
  (G6), and the remark before it that they do not mention strict epimorphisms, p. 33; 3.4, the
  profinite topology on $\operatorname{Aut}(F)$ and its continuous action on each $F(X)$,
  pp. 35–36, and Theorem 3.5 (a), the equivalence, for an essentially small Galois category, p. 36;
  5.22 and 5.23, the verification of the axioms, pp. 77–78, and Theorem 5.24, for any connected
  scheme, p. 78; Exercises 5.16 and 5.19, p. 81 (the connected objects, and $F_{\bar x}$ as the set
  of geometric points over $\bar x$).
- Mathlib, at the revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` that `lake-manifest.json`
  pins, <https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Galois>:
  `Basic.lean`, `PreGaloisCategory` (line 66), `PreGaloisCategory.FiberFunctor` (line 83) and
  `GaloisCategory` (line 409), after Lenstra's Definition 3.1 with the factorization of (G 3) left
  out, as its module documentation says; `Equivalence.lean`, `functorToContAction` (line 40) and its
  `IsEquivalence` instance, tagged Stacks 0BN4 (lines 89–90); `Topology.lean`, the topology of
  `Aut F` (line 75), compact (line 108) and totally disconnected (line 113), and
  `continuousSMul_aut_fiber` (line 131); `Prorepresentability.lean`, `PointedGaloisObject.isColimit`
  (line 180).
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
