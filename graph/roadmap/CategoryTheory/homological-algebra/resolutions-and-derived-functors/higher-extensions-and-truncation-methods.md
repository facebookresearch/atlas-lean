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

Extend the short-extension comparison to actual sequence maps and higher splicing. Keep
that classification distinct from truncation filtrations; page identifications require
their own hypotheses and construction. For each lifting criterion, define the obstruction
before proving its vanishing equivalent to an actual lift;
the obstruction class characterizes the existence of a lift.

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

### Periodic classes and original boundary readers

Use actual projective-resolution lifts and augmentations to compute higher Yoneda
composition, including periodic module examples. Track the original representative,
its degree and the order of composition through the cohomology-to-Ext comparison.
Nonzero classes and coefficient maps that kill them give concrete controls on the reader.

For Postnikov and low-degree exact sequences, retain the native connecting morphism
and the two endpoint cohomology maps. Develop the ordinary right-derived coefficient
square with independent degree indices, then relate it to the specified model reader.
These maps form a computation criterion only after the required exactness and
acyclicity statements are established.

## Depends on

- [The derived category](../homotopy-and-derived-categories/derived-category.md)
- [Cochain complexes](../complexes-and-homology/cochain-complex.md)
- [The endpoint-fixing Ext-one classification](classification-of-short-exact-extensions-by-ext/classifying-equiv.md)
- [Exact couples for truncation filtrations](../spectral-sequences/exact-couples.md)

## Proof depends on

- [The Hom-cochain comparison with derived Ext](projective-linear-ext-and-derived-category-ext/linear-yoneda-homology-iso-ext.md)
- [Spectral sequence pages and indexing](../spectral-sequences/pages-and-indexing.md)
- [The full Hom cochain complex](../complexes-and-homology/hom-cochains-from-a-chain-complex/hom-cochain-complex.md)

## Publication supplement

15 December 2026. The public [supplied resolution and faithful native Ext-action source](https://github.com/facebookresearch/atlas-lean/pull/54727)
retains original chain terms, augmentations and higher composition, including a genuine
integral matrix-ring control. Native validation is pending; higher-extension classification
and the Postnikov/filtered-reader comparisons remain distinct development criteria.

Further source supplement, 15 December 2026: [ordinary Ext coefficient maps in the right tensor batch](https://github.com/facebookresearch/atlas-lean/pull/54745)
retain the original derived coefficient morphisms and their universe transport. Native
validation is pending; higher-extension classification, Yoneda splicing and filtered
reader comparisons remain separate milestones.

## Sources

- Henri Cartan and Samuel Eilenberg, *Homological Algebra*, Princeton University Press, 1956, [book](https://doi.org/10.1515/9781400883844), “Extensions,” “Spectral Sequences,” and “Hyperhomology”.
- Sergei I. Gelfand and Yuri I. Manin, *Methods of Homological Algebra*, second edition, Springer, 2003, [Derived Categories and Derived Functors](https://doi.org/10.1007/978-3-662-12492-5_3), [Triangulated Categories](https://doi.org/10.1007/978-3-662-12492-5_4).
- The Stacks Project, *Derived Categories*, “Cartan–Eilenberg resolutions” ([Tag 015G](https://stacks.math.columbia.edu/tag/015G)), “Filtered derived category and injective resolutions” ([Tag 015O](https://stacks.math.columbia.edu/tag/015O)), and “Ext groups” ([Tag 06XP](https://stacks.math.columbia.edu/tag/06XP)), at revision `a04446e57ec1fbc252a871afcec7752fb2807b14`.

- Mathlib, at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Ext and Yoneda composition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/DerivedCategory/Ext/Basic.lean) and [graded direct-sum rings](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/DirectSum/Ring.lean), for the graded composition and finite-support algebraic conventions.

- Nicolas Spaltenstein, [*Resolutions of unbounded complexes*](https://www.numdam.org/item/CM_1988__65_2_121_0/), Compositio Mathematica, 1988, for the K-model comparison strand.


## Further public source, 15 December 2026

[Additive homotopy fibres and principal presentations](https://github.com/facebookresearch/atlas-lean/pull/54800)
and [projective-family endomorphism comparisons](https://github.com/facebookresearch/atlas-lean/pull/54811)
add maps and clients for the existing higher-extension programme. The [supplied-model
source](https://github.com/facebookresearch/atlas-lean/pull/54750) also has mathematical
documentation at its fixed published head. Native validation is pending; extension
classification, splicing and ordinary Postnikov edge comparisons remain open milestones.
