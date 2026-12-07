# A cocartesian edge over a base equivalence is an equivalence

Let $p:E\to B$ be an inner fibration of simplicial sets with $B$ a quasi-category, so that $E$ is also a quasi-category. Let $e:x\to y$ be a specified $p$-cocartesian edge. If the image $u=p(e)$ is an equivalence in the homotopy category of $B$, then $e$ is an equivalence in the homotopy category of $E$. The predicate on both edges is `SSet.Edge.IsEquivalence`, not weak equivalence of the representing simplicial maps. No hypothesis that $p$ admits cocartesian lifts of all base edges is needed.

Here the inner-fibration hypothesis is relative: for every $n\geq 2$ and $0<i<n$, write $\iota:\Lambda_i^n\hookrightarrow\Delta^n$ for the inner horn inclusion. For any $a:\Lambda_i^n\to E$ and $b:\Delta^n\to B$ with $p\circ a=b\circ\iota$, there is $c:\Delta^n\to E$ with $c\circ\iota=a$ and $p\circ c=b$. The filler must lie over the specified base simplex $b$; the absolute quasi-category condition on $B$ alone does not give this relative lift.

## Proof sketch

In the base, fill the horn $\Lambda^2_0$ with $01=u$ and $02=\mathrm{id}_{p(x)}$ by the initial outer-horn criterion for an equivalence. This yields a base triangle with $12=v$ and with the literal degenerate edge $02=\mathrm{id}_{p(x)}$. Apply the relative cocartesian lifting property of $e$ to the horn with $01=e$ and $02=\mathrm{id}_x$ over that triangle. Write $a$ for its filling and $g:y\to x$ for its edge $12$ over $v$.

Now form a horn $\Lambda^3_0$ on vertices $(x,y,x,y)$, with faces $012=a$, $013=s_1e$ and $023=s_0e$. The common edges agree. Fill its image in $B$ using the same absolute initial outer-horn criterion on $u$. Lift that base filling by relative cocartesianness of $e$. Face $123$ of the lifted tetrahedron is a triangle $b$ with consecutive edges $g,e$ and long edge $\mathrm{id}_y$. The two triangles use the same $g$ and give the actual inverse structure on $e$; this structure induces an isomorphism in the homotopy category.

Equivalently, apply the Cartesian equivalence criterion to $p^{\mathrm{op}}$. Opposite simplicial sets interchange the relative first-edge and final-edge outer-horn tests. An invertible base edge is essential: the nondegenerate edge of $\Delta^1$ is cocartesian for the identity fibration, and its representing map is an isomorphism of simplicial sets, but the edge is not invertible in $[1]$.

## Depends on

- [Quasi-category](../quasi-category.md)
- [Is Cocartesian Edge](../../not-yet-classified/categorical-cocartesian-sections/is-cocartesian-edge.md)
- [Is Equivalence](../../not-yet-classified/edge-equivalence/is-equivalence.md)

## Proof depends on

- [Is Equivalence of an inverse structure](../../not-yet-classified/edge-equivalence/is-equivalence-2.md)

## Expansion

Supply the absolute initial outer-horn extension criterion for the equivalence $u$ in $B$, in dimensions two and three. Match the specified first edge in each relative lifting problem and the literal degenerate diagonals of the two inverse triangles with the inverse structure that gives the edge equivalence in the homotopy category.

## Sources

- Jacob Lurie, [*Higher Topos Theory*](https://www.math.ias.edu/~lurie/papers/HTT.pdf), Annals of Mathematics Studies 170, Princeton University Press, 2009, Proposition 1.2.4.3 (initial outer horns with a specified equivalence); Proposition 2.4.1.5, printed p. 116 (the Cartesian statement, dualized here); Proposition 2.4.1.8 and its proof, pp. 118–119 (relative first-edge horn convention).
- Mathlib, [`SSet.InnerFibration` at `fc4f59e577fe`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/Quasicategory/InnerFibration.lean#L62-L98), for the relative inner-horn lifting definition and the quasi-category consequence.
