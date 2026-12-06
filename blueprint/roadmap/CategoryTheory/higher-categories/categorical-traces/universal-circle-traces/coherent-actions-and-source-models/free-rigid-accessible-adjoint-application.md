# Accessible dualizable-object functors and free rigid adjoints

Fix universes $U\in V$, using $U$-small categories and taking their category
and its mapping spaces in $V$. The full dualizable-object construction
$C\mapsto C^{\mathrm{rig}}$ preserves $U$-small limits and filtered colimits.
On symmetric monoidal categories it has a left adjoint (rigidification); composing
rigidification with the free symmetric monoidal functor gives the free rigid
functor on underlying categories. Its output is rigid. For $1\leq m\leq n$,
the free rigid functor in dimension $n$ carries $(\infty,m)$-categories to
$(\infty,m)$-categories. The full subcategory $C^{\mathrm{rig}}$ retains all
morphisms among its objects, not just equivalences.

## Proof sketch

For limits, duality data over a dualizable object form a contractible space.
The diagram of duality data commutes with monoidal limits, so pointwise
dualizability gives compatible duals, not merely a family of unrelated choices.
Fullness verifies the comparison on morphisms. For filtered colimits, use the
levelwise filtered colimit of complete Segal diagrams and the finite-pointed-set
Segal conditions: the finite limit tests commute with filtered colimits of
spaces. In particular the inverse and triangle witnesses in the homotopy
$1$-category are finite data. An object, its dual, evaluation, coevaluation and
the two triangle witnesses therefore occur together at one stage; morphisms
between the resulting objects are the original morphisms because the
subcategories are full. This also works in higher dimension: dualizability is
tested in the homotopy $1$-category, not by imposing adjoints in all dimensions.

In dimension one use the $U$-combinatorial model of special symmetric monoidal
diagrams of categories in TV, Theorem 2.10. It gives $U$-local presentability
and a set of generators compact at a common sufficiently large regular
cardinal in $U$. The higher complete Segal presentations likewise use an
accessible localization of the corresponding presheaf diagram category, with
the symmetric monoidal Segal conditions. Apply the accessible adjoint theorem
to the limit-preserving functor, using its filtered-colimit preservation at
this cardinal. Local presentability is relative to $U$; it is not a claim of
arbitrary $V$-indexed colimits. For rigidification $R$, the unit into
$R(A)^{\mathrm{rig}}$ induces a section of its inclusion into $R(A)$ by adjunction;
composing with the inclusion gives the identity up to equivalence, so all
objects of $R(A)$ are dualizable. Finally $(\iota_m C)^{\mathrm{rig}}\simeq
\iota_m(C^{\mathrm{rig}})$, where $\iota_m$ retains only invertible cells above
degree $m$. Comparing the adjunctions against arbitrary targets via this right
adjoint to inclusion identifies the dimension-$n$ free rigidification of a lower
dimensional input with the inclusion of its dimension-$m$ free rigidification.

## Depends on

- [Symmetric monoidal infinity-category](../../../../monoidal-categories/higher-algebra/derived-morita-theory/monoidal-categories-and-algebras/symmetric-monoidal-infinity-category.md)
- [Dualizable object in a symmetric monoidal higher category](../../../../monoidal-categories/higher-algebra/derived-morita-theory/stable-linear-categories/dualizable-object.md)

## Proof depends on

- [Presentable infinity-category](../../../../accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/presentable-infinity-category.md)
- [Representability criterion for higher adjoints](../../../infinity-category-theory/yoneda-and-presheaves/representability-criterion-for-adjoints.md)
- [Filtered colimits and small limits in spaces](../../../../limits-and-colimits/infinity-categorical-limits/filtered-colimits-small-limits-spaces.md)
- [Complete multi-fold Segal model structures](../../../../../Topology/simplicial-homotopy-theory/development-route/multi-fold-segal-models.md)

## Expansion

Separate presentability and the regular-cardinal bound, limit-compatible duality
data, filtered descent of the duality witnesses, rigidity of the adjoint output,
and compatibility with inclusion of the lower-dimensional categories.

## Sources

- Bertrand Toën and Gabriele Vezzosi, *Caractères de Chern, traces équivariantes et géométrie algébrique dérivée*, Selecta Mathematica 21 (2015), 449–554, [DOI](https://doi.org/10.1007/s00029-014-0158-6), [author edition](https://arxiv.org/pdf/0903.3292v2), Definitions 1.7–1.8, Proposition 1.9(2), Theorem 2.10 and Lemma 2.11.
- Marc Hoyois, Sarah Scherotzke and Nicolò Sibilla, *Higher traces, noncommutative motives, and the categorified Chern character*, Advances in Mathematics (2017), [DOI](https://doi.org/10.1016/j.aim.2017.01.008), [author edition](https://arxiv.org/pdf/1511.03589v3), §2.2, pp. 9–10.
- Jacob Lurie, *Higher Algebra*, [2017 edition](https://www.math.ias.edu/~lurie/papers/HA.pdf), Lemma 4.6.1.10 and Proposition 4.6.1.11, for limits.
- Jacob Lurie, *Higher Topos Theory*, Princeton University Press (2009), [corrected edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 5.3.3.3 and Corollary 5.5.2.9.
