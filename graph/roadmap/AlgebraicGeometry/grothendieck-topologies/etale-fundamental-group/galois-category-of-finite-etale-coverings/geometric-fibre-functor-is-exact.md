# The geometric fibre functor is exact

Let $X$ be a scheme and $\bar x$ a geometric point of $X$. The functor
$F_{\bar x} \colon \mathrm{F\acute{E}t}_X \to \mathrm{FinSet}$ of geometric points over $\bar x$
preserves finite limits and finite colimits. In particular it takes the terminal object to a
one-point set, commutes with fibre products, with finite coproducts and with quotients by finite
groups of automorphisms, and takes epimorphisms of $\mathrm{F\acute{E}t}_X$ to surjections: the
axioms (G 4) and (G 5) for $F_{\bar x}$, in the form of Mathlib's
`CategoryTheory.PreGaloisCategory.FiberFunctor` (`preservesTerminalObjects`, `preservesPullbacks`,
`preservesFiniteCoproducts`, `preservesQuotientsByFiniteGroups`, `preservesEpis`).

The functor $F_{\bar x}$ is the base change along $\bar x$, which is exact, followed by an
equivalence of categories.

## Depends on

- [The geometric fibre functor on finite étale coverings](geometric-fibre-functor-on-finite-etale-coverings.md),
  for $F_{\bar x}$
- [Finite limits of finite étale coverings](finite-limits-of-finite-etale-coverings.md), for the
  finite limits of $\mathrm{F\acute{E}t}_X$
- [Finite colimits of finite étale coverings](finite-colimits-of-finite-etale-coverings.md), for
  the finite colimits of $\mathrm{F\acute{E}t}_X$

## Proof depends on

- [Base change of finite étale coverings is exact](base-change-of-finite-etale-coverings-is-exact.md),
  for the base change along $\bar x$
- [Finite étale schemes over a separably closed field](finite-etale-schemes-over-a-separably-closed-field.md),
  for the equivalence with finite sets

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Lemma 58.5.5 (Tag 0BNB), its proof, where $F_{\bar x}$ is the base change along $\bar x$ and is
  exact by Lemma 58.5.2 (Tag 0BN9).
- A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in Mathematics
  224, Springer, 1971; read in the annotated edition of the Société Mathématique de France
  (Documents Mathématiques 3, 2003), arXiv:math/0206203v2: Exposé V, §4, axioms (G 4) and (G 5),
  p. 98.
