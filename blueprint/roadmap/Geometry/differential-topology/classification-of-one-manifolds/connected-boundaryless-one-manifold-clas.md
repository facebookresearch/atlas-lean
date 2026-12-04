# Classification of connected $1$-manifolds without boundary

Every connected, Hausdorff,
second-countable smooth $1$-manifold $M$ without boundary is diffeomorphic either to the circle
$S^1$ or to the real line $\mathbb{R}$.

## Moving labelled intervals: the order obstruction

The issue is with a **family of parametrised balls**, not a single ball.

A positive parametrisation on each component does not make all embeddings of a labelled disjoint union of closed intervals isotopic. In the oriented line, take two copies of $[-1,1]$, send them to $x\mapsto x-2$ and $x\mapsto x+2$, and exchange the two formulas in the second embedding. Both embeddings preserve orientation on both components. Their image subsets even agree. During an isotopy, the centre of the second interval minus the centre of the first would change from 4 to −4. At a zero the map of the disjoint union would not be injective. This rules out even a continuous path of embeddings, not just a smooth isotopy.

There is an exact replacement in dimension one. For increasing, smoothly embedded labelled closed intervals in the line, **linear order** is necessary and sufficient. Given the same order, interpolate the two maps on each interval by convex combinations in a common oriented coordinate. Derivatives stay positive, and the gap between the right endpoint of a piece and the left endpoint of the next is a convex combination of two strictly positive gaps. Each time slice is still an embedding. This proves the corresponding interior statement for a segment or ray as well.

In an oriented circle the invariant is **cyclic order**, not linear order. Under an isotopy the centres cannot collide; cut at the continuously moving first centre, or subtract its angle, to see that the cyclic order cannot change. Conversely, if both families have the same cyclic order, choose real lifts in each family, starting with label 1 and proceeding around the circle. Within each family all successive endpoint gaps, including the final gap back to the first left endpoint plus one period, are strictly positive. Interpolate the lifted parametrisations and project back. Positivity of the derivatives and of *all* these gaps gives a smooth isotopy. In particular two labelled intervals can exchange on the circle, whereas three can already have incompatible cyclic orders. For $m\ge1$ the line has $m!$ classes of positively parametrised labelled intervals and the circle has $(m-1)!$.

The surface argument needs neither of these false transitivity assertions in dimension one. In the interior of a connected surface, moving a disc centre past another centre is possible: one can detour in a coordinate disc avoiding finitely many points. Shrinking the discs, moving centres in stages (temporary distinct parking positions avoid occupied destinations), and matching positive parametrisations in small charts gives the finite-disc argument used for holes. The counterexample changes neither that application nor the single-ball clause of Lemma 7.5. Nor is it about exchanging the two *unlabelled* images, or about fixing an ambient boundary pointwise.

## Sources

- Classification of connected boundaryless 1-manifolds; Milnor (1965); Hirsch.
- Frédéric Paulin, [*Topological Introduction to Geometry*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=270), p. 270, Lemma 7.5, second paragraph (finite family; the proof on p. 271 treats a single ball); compare the use for disc holes on [p. 275](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=275) and [p. 282](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=282).
