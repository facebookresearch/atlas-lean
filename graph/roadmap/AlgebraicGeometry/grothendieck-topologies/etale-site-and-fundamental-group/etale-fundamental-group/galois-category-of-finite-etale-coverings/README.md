# Finite étale coverings of a connected scheme form a Galois category

Let $X$ be a connected scheme and $\bar x \colon \operatorname{Spec} \Omega \to X$ a geometric point,
with $\Omega$ algebraically closed. Write $\mathrm{F\acute{E}t}_X$ for the category of finite étale
morphisms $Y \to X$, with $X$-morphisms, and $F_{\bar x}(Y)$ for the set of geometric points of $Y$
over $\bar x$. The pair $(\mathrm{F\acute{E}t}_X, F_{\bar x})$ satisfies the axioms (G 1) to (G 6) of
a Galois category in Lenstra's form of Grothendieck's, which does not mention strict epimorphisms,
without the factorization in (G 3). For any
such pair, the group $\operatorname{Aut}(F)$ with its profinite topology acts continuously on each
finite set $F(Y)$, and $Y \mapsto F(Y)$ is an equivalence onto the finite sets with a continuous
action of $\operatorname{Aut}(F)$. With $\pi_1(X, \bar x) = \operatorname{Aut}(F_{\bar x})$, the
[arithmetic fundamental group](../../etale-fibre-frobenius/arithmetic-fundamental-group.md),
this gives the classification of finite étale coverings of
[The étale fundamental group and first étale cohomology with finite coefficients](../etale-fundamental-group-and-first-cohomology.md),
its item 1. The pages follow the Stacks Project, Sections 58.3 to 58.6, and SGA 1, Exposé V, §4.

The finite limits and colimits of $\mathrm{F\acute{E}t}_X$ and their base change come first, then the
fibre functor, its exactness and the structure of monomorphisms and connected objects, then the
axioms, the equivalence for a Galois category, and the comparison of the arithmetic fundamental
group with the automorphism group of the fibre functor with values in finite sets.

For [Finite étale coverings are étale-locally split](finite-etale-coverings-are-etale-locally-split.md):
a finite étale morphism is finite, flat and locally of finite presentation, hence finite locally
free (Lemma 29.49.2, Tag 02KB), so that the number of pieces is the degree of $f$, a locally
constant function on the target.

- [Finite limits of finite étale coverings](finite-limits-of-finite-etale-coverings.md)
- [Finite coproducts of finite étale coverings](finite-coproducts-of-finite-etale-coverings.md)
- [Separating the points of a finite fibre by idempotents](separating-a-finite-fibre-by-idempotents.md)
- [Finite unramified morphisms as disjoint unions of closed immersions étale-locally](finite-unramified-morphisms-as-closed-immersions.md)
- [A direct image basis on a base-changed affine chart](direct-image-basis-on-a-base-changed-affine-chart.md)
- [Local freeness and degree of a finite flat morphism locally of finite presentation](finite-locally-free-degree.md)
- [Finite étale coverings are étale-locally split](finite-etale-coverings-are-etale-locally-split.md)
- [Finite colimits of finite étale coverings](finite-colimits-of-finite-etale-coverings.md)
- [Base change of finite étale coverings is exact](base-change-of-finite-etale-coverings-is-exact.md)
- [Finite étale schemes over a separably closed field](finite-etale-schemes-over-a-separably-closed-field.md)
- [The étale fundamental group of the spectrum of a field is its absolute Galois group](fundamental-group-of-the-spectrum-of-a-field.md)
- [The geometric fibre functor on finite étale coverings](geometric-fibre-functor-on-finite-etale-coverings.md)
- [The geometric fibre functor is exact](geometric-fibre-functor-is-exact.md)
- [Monomorphisms of finite étale coverings](monomorphisms-of-finite-etale-coverings.md)
- [Connected finite étale coverings](connected-finite-etale-coverings.md)
- [The geometric fibre functor reflects isomorphisms](geometric-fibre-functor-reflects-isomorphisms.md)
- [Finite étale coverings form a pre-Galois category with a fibre functor](finite-etale-coverings-form-a-pre-galois-category.md)
- [A Galois category is equivalent to finite continuous Aut(F)-sets](galois-category-equivalence.md)
- [The arithmetic fundamental group is the automorphism group of the fibre functor](arithmetic-fundamental-group-is-aut-of-the-fibre-functor.md)

## Sources

- H. W. Lenstra, *Galois theory for schemes*, electronic third edition (2008), <https://websites.math.leidenuniv.nl/algebra/GSchemes.pdf>: Definition 3.1, the axioms (G1) to
  (G6), and the remark before it that they do not mention strict epimorphisms, p. 33.
- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Section 58.3 (Tag 0BMQ), Galois categories, with Definition 58.3.6 (Tag 0BMY) and Proposition
  58.3.10 (Tag 0BN4); Section 58.5 (Tag 0BL6), with Lemma 58.5.2 (Tag 0BN9) and Lemma 58.5.5 (Tag
  0BNB); Definition 58.6.1 (Tag 0BNC) and Theorem 58.6.2 (Tag 0BND); Lemma 29.49.2 (Tag 02KB).
- A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in Mathematics
  224, Springer, 1971; read in the annotated edition of the Société Mathématique de France
  (Documents Mathématiques 3, 2003), arXiv:math/0206203v2, whose page numbers are given: Exposé V,
  §4, the axioms (G 1) to (G 6), p. 98.
- Mathlib, at the revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` that `lake-manifest.json`
  pins: `Mathlib/CategoryTheory/Galois/Basic.lean` (`PreGaloisCategory`, `FiberFunctor`,
  `GaloisCategory`), `Equivalence.lean` (`functorToContAction` and its `IsEquivalence` instance),
  `Topology.lean` (the topology of `Aut F` and `continuousSMul_aut_fiber`).

- [Fibre-functor automorphisms form the arithmetic fundamental group of any scheme](aut-fintype-fibre-functor-continuous-mul.md)
