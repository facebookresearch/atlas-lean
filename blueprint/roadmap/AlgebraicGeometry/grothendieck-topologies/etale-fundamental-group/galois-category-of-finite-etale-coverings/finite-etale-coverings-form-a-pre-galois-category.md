# Finite étale coverings form a pre-Galois category with a fibre functor

Let $X$ be a connected scheme and $\bar x \colon \operatorname{Spec} \Omega \to X$ a geometric point,
with $\Omega$ algebraically closed. Then the category $\mathrm{F\acute{E}t}_X$ of finite étale
morphisms $Y \to X$ is a `CategoryTheory.PreGaloisCategory`, and the functor
$F_{\bar x} \colon \mathrm{F\acute{E}t}_X \to \mathrm{FinSet}$ of geometric points over $\bar x$ is
a `CategoryTheory.PreGaloisCategory.FiberFunctor`; so $\mathrm{F\acute{E}t}_X$ is a
`CategoryTheory.GaloisCategory`. That is:

1. $\mathrm{F\acute{E}t}_X$ has a terminal object, fibre products, finite coproducts and quotients
   by finite groups of automorphisms, and every monomorphism of $\mathrm{F\acute{E}t}_X$ induces an
   isomorphism onto a direct summand of its target;
2. $F_{\bar x}$ preserves the terminal object, fibre products, finite coproducts and quotients by
   finite groups of automorphisms, takes epimorphisms to surjections, and reflects isomorphisms.

These are the axioms (G 1) to (G 6), without the factorization in (G 3).

## Depends on

- [The geometric fibre functor on finite étale coverings](geometric-fibre-functor-on-finite-etale-coverings.md),
  for $F_{\bar x}$

## Proof depends on

- [Finite limits of finite étale coverings](finite-limits-of-finite-etale-coverings.md), for the
  terminal object and fibre products
- [Finite colimits of finite étale coverings](finite-colimits-of-finite-etale-coverings.md), for
  finite coproducts and quotients by finite groups
- [Monomorphisms of finite étale coverings](monomorphisms-of-finite-etale-coverings.md), for the
  direct summands
- [The geometric fibre functor is exact](geometric-fibre-functor-is-exact.md), for the exactness of
  $F_{\bar x}$
- [The geometric fibre functor reflects isomorphisms](geometric-fibre-functor-reflects-isomorphisms.md),
  for (G 6)

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Lemma 58.5.5 (Tag 0BNB), for a connected scheme $X$ and a geometric point $\bar x$, the functor
  $F_{\bar x}$ defines a Galois category in the sense of Definition 58.3.6 (Tag 0BMY).
- A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in Mathematics
  224, Springer, 1971; read in the annotated edition of the Société Mathématique de France
  (Documents Mathématiques 3, 2003), arXiv:math/0206203v2: Exposé V, §4, the axioms (G 1) to (G 6),
  p. 98.
- Mathlib, at the revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` that `lake-manifest.json`
  pins: `CategoryTheory.PreGaloisCategory`, `CategoryTheory.PreGaloisCategory.FiberFunctor` and
  `CategoryTheory.GaloisCategory`, in `Mathlib/CategoryTheory/Galois/Basic.lean`.
