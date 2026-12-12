# Self-framing with implicit dynamic frames

A heap assertion is semantically self-framing when, with the environment and the permission mask held fixed, changing the values of cells to which the mask gives no permission cannot turn a satisfied assertion into a false one.

## Idea

A field has a value in a total heap even where the current mask gives no permission to read it, so the claim $x.f=5$ alone can be invalidated by changing an unowned cell. Starring it with positive permission for the same cell, $\operatorname{acc}(x.f,q)*x.f=5$ with any $q>0$, protects the observation, because the agreement test uses the whole mask in which the assertion holds; the permission need not be a write permission. The partial-heap reading of points-to agrees with the total one only when points-to is intuitionistic: if the mask gives share $1$ to $x.f$ and $\tfrac12$ to a distinct cell $y.f$, then $x.f\mathrel{\overset{1/2}{\mapsto}}v$ holds (for the value $v$ stored at $x.f$), while an exact singleton points-to fails on the two-cell restricted heap.

## Statements

- [Semantic self-framing of a heap assertion](self-framing.md)
- [Total heaps, permission masks and restriction](permission-masks.md)
- [Fractional points-to separates accessibility from the field value](points-to.md)
- [Total and partial heaps agree on the positive fractional assertion fragment](correspondence.md)
