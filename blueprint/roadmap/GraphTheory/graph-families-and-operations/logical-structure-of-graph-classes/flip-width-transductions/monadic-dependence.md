# Bounded flip-width implies monadic dependence

Every class $\mathcal C$ of finite simple graphs of bounded flip-width is monadically dependent: there is no first-order transduction from $\mathcal C$ onto the class of all finite graphs, in the sense of producing every finite graph among its outputs.

## Proof

Suppose such a transduction existed. By closure under first-order transductions, its outputs would have bounded flip-width. In particular, for radius one there would be a single integer $k$ bounding $\mathrm{fw}_1$ on all finite graphs. But there is a finite graph with $\mathrm{fw}_1>k$. This contradiction excludes the transduction, which is precisely the transduction criterion for monadic dependence.

## Depends on

- [Flip-width](../flip-width.md)
- [First-order transductions of graph classes](../first-order-transduction-of-graph-classes.md)
- [Stable, dependent, monadically stable and monadically dependent classes](../monadically-stable-and-monadically-dependent-classes.md)

## Proof depends on

- [Closure of bounded flip-width under transductions](transduction-closure.md)
- [Radius-one flip-width is unbounded on finite graphs](unbounded-radius-one-width.md)

## Sources

- S. Toruńczyk, “Flip-width: Cops and Robber on dense graphs,” FOCS 2023. Full version, arXiv:2302.00352v3, Corollaries 5.23, 8.3 and 8.4, and Definition 10.3.
