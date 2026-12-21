# The Čech spectral sequence of a covering

Let $\mathcal C$ be a site with specified covering families and let
$\mathcal U=(U_i\to U)_{i\in I}$ be one such covering. Covers are stable under
composition and base change, with the pullbacks along covering arrows required
to exist, and single isomorphisms are covers. Let $F$ be a sheaf of abelian
groups on $\mathcal C$. Write $H^q(V,F)$ for the $q$th right derived functor of
sections over $V$ evaluated at $F$, and $\mathcal H^q(F)$ for the **presheaf**
$V\mapsto H^q(V,F)$ with the induced restrictions.

For an abelian presheaf $P$, let $\check H^p(\mathcal U,P)$ be the cohomology in
degree $p$ of the nonnegative complex with terms

$$
\check C^p(\mathcal U,P)=
\prod_{(i_0,\ldots,i_p)\in I^{p+1}}
P(U_{i_0}\times_U\cdots\times_U U_{i_p}).
$$

The differential sums the restrictions along projections omitting one factor,
with sign $(-1)^j$ for omission in position $j$, starting at zero.

There is a cohomological spectral sequence, natural in $F$, with

$$
E_2^{p,q}=\check H^p(\mathcal U,\mathcal H^q(F))
\quad\Longrightarrow\quad H^{p+q}(U,F),\qquad p,q\ge 0.
$$

The differential on page $r$ has bidegree $(r,1-r)$. In each total degree $n\ge 0$,
the terms $E_\infty^{p,n-p}$ are the successive quotients of a finite decreasing
filtration of $H^n(U,F)$.

## Depends on

- [Grothendieck topologies](../grothendieck-topologies-and-coverages/grothendieck-topology.md)
- [The abelian category of sheaves](../sheafification-and-limits-of-sheaves/the-abelian-structure-on-a-category-of-sheaves/statement.md)
- [Right derived functors](../../homological-algebra/resolutions-and-derived-functors/right-derived-functors/right-derived-functors-from-injective-resolution/statement.md)
- [The Čech complex of a presheaf](cech-complex-of-a-presheaf.md), with products over $U$ for this family
- [Spectral sequence pages and indexing](../../homological-algebra/spectral-sequences/pages-and-indexing.md)
- [Convergence and the induced filtration](../../homological-algebra/spectral-sequences/convergence-and-extensions.md)

## Proof depends on

- [Resolution comparisons for sheaves and diagrams](sheaf-and-diagram-resolution-comparisons.md):
  the derived inclusion of sheaves into presheaves, injective Čech acyclicity and
  the spectral sequence of the composite with degree-zero Čech cohomology.

## Sources

- Mathlib, [`CategoryTheory.cechComplexFunctor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/SheafCohomology/Cech.lean#L64),
  for the complex when the slice over $U$ has finite products.
- The Stacks Project authors, *The Stacks Project*, revision
  `c304430680067bbf297f5de395d173e0d2e42e3a` (2026), *Cohomology on Sites*,
  [Lemma 21.10.6](https://stacks.math.columbia.edu/tag/03AZ) and its proof;
  *Derived Categories*, [Lemma 13.22.2](https://stacks.math.columbia.edu/tag/015N)
  for the grading and convergence (not read; unverified).
- The Stacks Project authors, *The Stacks Project*, revision
  `c304430680067bbf297f5de395d173e0d2e42e3a` (2026), *Sites*,
  [Definition 7.6.2](https://stacks.math.columbia.edu/tag/00VH);
  *Cohomology on Sites*, [§21.7](https://stacks.math.columbia.edu/tag/01FU),
  discussion of (21.7.2.1), and [§21.8](https://stacks.math.columbia.edu/tag/03AK),
  equation (21.8.0.1) and Definition 21.8.1 (not read; unverified).
