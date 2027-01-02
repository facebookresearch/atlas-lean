# Picard representability and cohomology bounds for duality

The dual abelian variety and the dual abelian scheme require both a space representing line bundles in families and control of its dimension. For a morphism of schemes $f\colon X\to S$, write $\mathcal{P}ic_{X/S}$ for the fppf sheaf associated with $T\mapsto\operatorname{Pic}(X\times_S T)$. A universal $\mathcal O$-morphism is one for which the canonical map $\mathcal O_T\to (f_T)_*\mathcal O_{X_T}$ is an isomorphism after every base change $T\to S$. In particular, when $f$ is proper, flat, of finite presentation and a universal $\mathcal O$-morphism with a section $e$, the split sequence identifies $\mathcal{P}ic_{X/S}(T)$ with the group of classes of line bundles on $X_T$ rigidified along $e_T$.

The following are the remaining targets. Items 1–4 record results as presented in Robert's draft. Item 5 restricts the argument in the draft by van der Geer and Moonen to abelian varieties. The drafts are not settling references.

1. (Artin; Raynaud.) If $f$ is proper, flat, locally of finite presentation and cohomologically flat
   in dimension zero, $\mathcal{P}ic_{X/S}$ is a quasi-separated algebraic space; if moreover $f$ is
   a universal $\mathcal{O}$-morphism with a section, there is a universal rigidified line bundle on
   $X \times_S \mathcal{P}ic_{X/S}$; its Lie algebra is $R^1 f_* \mathcal{O}_X$; if the geometric
   fibres are integral it is separated, and if moreover $f$ is smooth its closed subspaces of finite
   type over $S$ are proper (Robert, Theorem 2.3.4 (i)–(iii), (v)).
2. (Grothendieck.) If $f$ is projective, flat, of finite presentation with integral geometric
   fibres, $\mathcal{P}ic_{X/S}$ is a separated scheme locally of finite presentation over $S$, a
   disjoint union of quasi-projective pieces indexed by Hilbert polynomials (Robert, Theorem 2.3.4
   (vi)).
3. Over a field $k$, for $X$ proper and geometrically reduced, $\mathcal{P}ic_{X/k}$ is a scheme
   locally of finite type, separated if $X$ is geometrically integral; if $X$ is smooth and
   geometrically connected its identity component is proper, and projective if $X$ is projective, of
   dimension at most $\dim_k H^1(X, \mathcal{O}_X)$, with equality exactly when it is smooth
   (Robert, Corollary 2.3.5).
4. (Raynaud.) An abelian algebraic space over a scheme is an abelian scheme (Robert, Theorem 2.3.2).
5. For an abelian variety $X$ over a field $k$, $H^\bullet(X, \mathcal{O}_X)$ is a
   graded-commutative bialgebra of finite type with $H^0(X, \mathcal{O}_X) = k$, and $\dim_k H^1(X,
   \mathcal{O}_X) \le \dim X$ (van der Geer–Moonen, Proposition (6.15), through the Borel–Hopf
   structure theorem (6.12) and Corollary (6.13), for a connected graded bialgebra of finite type).

## Depends on

- [Line bundles rigidified along a section](line-bundles-rigidified-along-a-section.md)
- [The split relative Picard sequence](split-relative-picard-sequence.md)
- [Abelian scheme](../abelian-schemes/abelian-scheme.md), for the abelian schemes of 4 and the abelian varieties of 5
- [The fppf topology on schemes](../../grothendieck-topologies/zariski-flat-and-quasi-compact-topologies/fppf-topology-on-schemes.md)
- [The topology induced on an over category](../../../CategoryTheory/sites-and-sheaves/functors-of-sites-and-pullback/topology-on-an-over-category.md), for the site over $S$
- [Algebraic space as an fppf sheaf with étale presentation](../../algebraic-stacks/algebraic-spaces/algebraic-space-fppf-sheaf-definition.md)
- [Algebraic Space Over](../../algebraic-stacks/fppf-stacks-atlases-and-small-sites/general-stack-geometry/algebraic-space-over.md), for the quotient sheaf with its map to the base scheme
- [Etale Equivalence Presentation](../../algebraic-stacks/fppf-stacks-atlases-and-small-sites/etale-space-presentations/etale-equivalence-presentation.md), for the presenting relation

## Proof depends on

- [Algebraicity of the Picard stack as an open substack of coherent sheaves](../../algebraic-stacks/moduli-and-stack-cohomology/picard-stack-open-in-coherent-sheaves-and-algebraicity.md), for representability in the universal $\mathcal O$ case of 1, not the full cohomologically flat case
- [Standard results of coherent cohomology on projective varieties](../../birational-geometry/standard-results-of-coherent-cohomology.md), for finiteness of coherent cohomology over a field in the proper case and compatibility with field extension in 5

## Expansion

- Artin's criterion for algebraic spaces and its application to the Picard functor. Treat the universal rigidified bundle, the Lie algebra, separatedness and properness of the indicated closed subspaces individually.
- Grothendieck's projective case and its Hilbert and Quot scheme prerequisites. Over a field, separate the scheme criterion for quasi-separated group algebraic spaces from the dimension bound and the smoothness criterion for the identity component. The scheme criterion needs the existence of a dense schematic open subspace.
- Raynaud's theorem for abelian algebraic spaces over a scheme.
- For 5, separate the Künneth formula for the coproduct, vanishing above the dimension and the Borel–Hopf theorem for connected graded-commutative bialgebras of finite type over a perfect field. Include compatibility with extension to an algebraic closure, the degree-zero calculation and finiteness of coherent cohomology for abelian varieties.

## Sources

- [Stacks Project, Tag 0D24, as rendered on 2026-12-20 (copy accessed 15:41 UTC)](https://stacks.math.columbia.edu/tag/0D24), §99.11, Situation 99.11.1, Lemmas 99.11.4 and 99.11.7 with their proofs, and Proposition 99.11.8, for the sheaf, rigidification and the universal $\mathcal O$ case of representability.
- D. Robert, [*Theory of abelian varieties and their moduli spaces*](https://www.math.u-bordeaux.fr/~damienrobert/pro/publications/books/avtheory.pdf), draft of 7 March 2023, pp. 12–14, Theorem 2.3.2, §2.3.2, (2.2)–(2.4), Theorem 2.3.4 and Corollary 2.3.5 with the accompanying arguments.
- G. van der Geer and B. Moonen, [*Abelian Varieties*, Chapter VI, The Picard scheme of an abelian variety](https://www.math.ru.nl/personal/bmoonen/BookAV/DualAV1.pdf), draft of 15 September 2011, §1 and Corollary (6.6), pp. 87–90, §2, (6.12)–(6.15), pp. 93–94, and the start of §3, p. 95.
- S. Bosch, W. Lütkebohmert and M. Raynaud, *Néron Models*, Ergebnisse der Mathematik (3) 21, Springer, 1990, Chapter 8 (not read; unverified).
