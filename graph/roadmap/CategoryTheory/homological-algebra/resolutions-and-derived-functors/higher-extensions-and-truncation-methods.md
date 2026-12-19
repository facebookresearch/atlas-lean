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

### Graded composition and coefficient actions

Where Ext groups and Yoneda products exist as abelian groups, form the graded
endomorphism object

$$
A_X=\bigoplus_{n\geq0}\operatorname{Ext}^n(X,X).
$$

Use ordinary endomorphism order: the product $v\cdot u$ is $v\circ u$.
Develop its unit and associative graded multiplication from the identity class
and Yoneda composition. The graded group
$M(X,Y)=\bigoplus_{n\geq0}\operatorname{Ext}^n(X,Y)$ has a left $A_Y$ action by
postcomposition and a right $A_X$ action by precomposition. The latter is a
left action of the ordinary opposite ring when both actions are bundled on the
left. Composition is balanced over the middle action:
$(w\circ a)\circ v=w\circ(a\circ v)$.
Keep this fixed order; graded commutativity is an additional property, not an
axiom of a general endomorphism ring.

Compare these operations with composition on Hom-complex cohomology through
actual augmentations and resolution maps. Retain the differential, shift and
cocycle-sign conventions in that comparison. Arbitrary coefficient maps give
precomposition and postcomposition maps; equivariance under endomorphism
rings requires the corresponding commutation or semilinearity squares.
Endpoint isomorphisms transport endomorphism rings by conjugation.

### Model comparisons and further applications

For derived-category objects, extend the graded operations through actual
K-projective or K-injective models when those models exist. Keep existence,
comparison of the original Hom complexes, and independence of the resulting
rings and actions as separate results. A general endpoint morphism does not
supply the conjugation used by an endpoint isomorphism.

Relate these operations to truncation towers and filtered Hom pairings after
constructing the filtered maps. The multiplicative spectral sequence and its
abutment identification require their own filtration and convergence
hypotheses. For specified lifting problems, derive how the obstruction and
lifting spaces transform under the actual coefficient actions.

## Completion criteria

The classification and composition results include all endpoint, augmentation, degree and
coefficient equations and their choice-independence laws. Their value cases contain raw
nonzero cocycles and independently defined output classes. The truncation result names its
exact tower and obstruction and proves the comparison of the actual morphisms. Bounded
truncation results do not discharge completeness or derived-limit hypotheses in the
unbounded branch.

## Depends on

- [The derived category](../homotopy-and-derived-categories/derived-category.md)
- [Cochain complexes](../complexes-and-homology/cochain-complex.md)
- [The endpoint-fixing Ext-one classification](classification-of-short-exact-extensions-by-ext/classifying-equiv.md)
- [Exact couples for truncation filtrations](../spectral-sequences/exact-couples.md)

## Proof depends on

- [Coherent derived comparisons](../homotopy-and-derived-categories/coherent-derived-comparisons.md)
- [The Hom-cochain comparison with derived Ext](projective-linear-ext-and-derived-category-ext/linear-yoneda-homology-iso-ext.md)
- [Spectral sequence pages and indexing](../spectral-sequences/pages-and-indexing.md)
- [The full Hom cochain complex](../complexes-and-homology/hom-cochains-from-a-chain-complex/hom-cochain-complex.md)

## Sources

- Henri Cartan and Samuel Eilenberg, *Homological Algebra*, Princeton University Press, 1956, [book](https://doi.org/10.1515/9781400883844), “Extensions,” “Spectral Sequences,” and “Hyperhomology”.
- Sergei I. Gelfand and Yuri I. Manin, *Methods of Homological Algebra*, second edition, Springer, 2003, [Derived Categories and Derived Functors](https://doi.org/10.1007/978-3-662-12492-5_3), [Triangulated Categories](https://doi.org/10.1007/978-3-662-12492-5_4).
- The Stacks Project, *Derived Categories*, “Cartan–Eilenberg resolutions” ([Tag 015G](https://stacks.math.columbia.edu/tag/015G)), “Filtered derived category and injective resolutions” ([Tag 015O](https://stacks.math.columbia.edu/tag/015O)), and “Ext groups” ([Tag 06XP](https://stacks.math.columbia.edu/tag/06XP)), at revision `a04446e57ec1fbc252a871afcec7752fb2807b14`.

- Mathlib, at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Ext and Yoneda composition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/DerivedCategory/Ext/Basic.lean) and [graded direct-sum rings](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/DirectSum/Ring.lean), for the graded composition and finite-support algebraic conventions.

- Nicolas Spaltenstein, [*Resolutions of unbounded complexes*](https://www.numdam.org/item/CM_1988__65_2_121_0/), Compositio Mathematica, 1988, for the K-model comparison strand.
