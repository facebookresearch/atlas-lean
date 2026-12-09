# Higher extensions and truncation methods

In an abelian category, Yoneda equivalence identifies n-fold exact extensions of one
object by another. Splicing, pullback and pushout relate these classes to Ext and to
morphisms in a derived category when the chosen Ext and derived-category constructions
supply that comparison.

Truncation towers form a related strand: their triangles and spectral objects organize
filtrations and obstructions for lifting cohomology morphisms. Higher-extension
classification and truncation-filtration computation require separate comparisons.
Bounded towers provide an initial convergence setting; unbounded towers retain their
additional completeness and derived-limit conditions.

## Expansion

Keep higher-extension composition and truncation obstructions as separate results.
Extend the short-extension comparison using actual sequence maps and higher splicing.

1. Define the product of Hom-cochain classes from composition of actual cocycles. Use the
   differential's Leibniz sign to prove descent modulo boundaries, with integer predecessor
   degrees even when the extension degrees are nonnegative. Do not define the product by
   transporting an already-given Ext product.
2. Lift the second class along the first coefficient resolution's augmentation under the
   required K-injective or acyclicity hypotheses. Prove independence of the lift and of the
   representatives, then identify the resulting class with Yoneda splicing and derived
   composition. The augmentation comparison and its homotopy are constructed data.
3. Establish coefficient and source naturality for the actual positive-degree class maps.
   Compute genuine nonsplit classes before applying the comparison, and use nonidentity
   coefficient maps and a positive-degree product to detect the resulting values. A product
   in a zero-differential graded cochain object alone is not an Ext calculation.
4. For truncation towers, construct the actual inclusion, projection and connecting maps.
   Define the lifting obstruction first and prove, under the stated hypotheses, that its
   vanishing is equivalent to the existence of a lift. Identify the relevant filtration and
   spectral-sequence maps rather than assuming the desired comparison isomorphism.

## Completion criteria

The classification and composition results include all endpoint, augmentation, degree and
coefficient equations and their choice-independence laws. Their value cases contain raw
nonzero cocycles and independently defined output classes. The truncation result names its
exact tower and obstruction and proves the comparison of the actual morphisms. Bounded
truncation results do not discharge completeness or derived-limit hypotheses in the
unbounded branch.

## Depends on

- [The derived category](../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category.md)
- [Cochain complexes](../complexes-and-homology/cochain-complex.md)
- [The endpoint-fixing Ext-one classification](classification-of-short-exact-extensions-by-ext/classifying-equiv.md)
- [Exact couples for truncation filtrations](../../CategoryTheory/homological-algebra/spectral-sequences/exact-couples.md)

## Proof depends on

- [Coherent derived comparisons](../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/coherent-derived-comparisons.md)
- [The Hom-cochain comparison with derived Ext](projective-linear-ext-and-derived-category-ext/linear-yoneda-homology-iso-ext.md)
- [Spectral sequence pages and indexing](../../CategoryTheory/homological-algebra/spectral-sequences/pages-and-indexing.md)

## Sources

- Henri Cartan and Samuel Eilenberg, *Homological Algebra*, Princeton University Press, 1956, [book](https://doi.org/10.1515/9781400883844), “Extensions,” “Spectral Sequences,” and “Hyperhomology”.
- Sergei I. Gelfand and Yuri I. Manin, *Methods of Homological Algebra*, second edition, Springer, 2003, [Derived Categories and Derived Functors](https://doi.org/10.1007/978-3-662-12492-5_3), [Triangulated Categories](https://doi.org/10.1007/978-3-662-12492-5_4).
- The Stacks Project, *Derived Categories*, “Cartan–Eilenberg resolutions” ([Tag 015G](https://stacks.math.columbia.edu/tag/015G)), “Filtered derived category and injective resolutions” ([Tag 015O](https://stacks.math.columbia.edu/tag/015O)), and “Ext groups” ([Tag 06XP](https://stacks.math.columbia.edu/tag/06XP)), at revision `a04446e57ec1fbc252a871afcec7752fb2807b14`.
