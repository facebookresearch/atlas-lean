# The rigid walking automorphism and its universal trace

Let $S^1=B\mathbb Z$ and set $W=\mathrm{Fr}^{\mathrm{rig}}(S^1)$. The unit of the
free rigid adjunction specifies a dualizable object $x$ in $W$ together with
its universal automorphism $u$. Put $z=\operatorname{Tr}_x(u)$ in $\operatorname{End}_W(1)$.
For every rigid symmetric monoidal $\infty$-category $C$ the space of symmetric
monoidal functors $W\to C$ is naturally $\operatorname{Map}(S^1,C^{\simeq})$,
the space of pairs consisting of an object and an automorphism. For arbitrary
$C$ the object of the pair must be dualizable, so one takes the core of $C^{\mathrm{rig}}$.

## Proof sketch

The free rigid adjunction identifies these functors with maps from $B\mathbb Z$
into $C^{\mathrm{rig}}$. A functor out of a groupoid factors through the core,
and the basepoint and positive generator specify the pair. Apply the duality
trace (coevaluation, the automorphism with the dual factor unchanged, and
evaluation with the symmetry) to the universal pair in $W$.

## Depends on

- [The free rigid symmetric monoidal infinity-category](free-rigid.md)
- [The circle infinity-group and its delooping](coherent-actions-and-source-models/circle-infinity-group-model.md)
- [Trace of an endomorphism of a dualizable object](../categorical-trace.md)

## Sources

- Bertrand Toën and Gabriele Vezzosi, *Caractères de Chern, traces équivariantes et géométrie algébrique dérivée*, Selecta Mathematica 21 (2015), 449–554, [DOI](https://doi.org/10.1007/s00029-014-0158-6), [author edition](https://arxiv.org/pdf/0903.3292v2), Proposition 2.17 and Theorem 2.18 proofs, pp. 40–42.
- Marc Hoyois, Sarah Scherotzke and Nicolò Sibilla, *Higher traces, noncommutative motives, and the categorified Chern character*, Advances in Mathematics (2017), [DOI](https://doi.org/10.1016/j.aim.2017.01.008), [author edition](https://arxiv.org/pdf/1511.03589v3), §2.3 preceding Theorem 2.14.
