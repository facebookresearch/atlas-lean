# The two-sided geometric bar of a topological monoid

The geometric two-sided bar realizes the simplicial space determined by a monoid and its left and right actions.

Let $G$ be a compactly generated Hausdorff topological monoid whose identity $1$ is strongly nondegenerate: $(G,\{1\})$ is a strong NDR pair. Let $Y$ and $X$ be compactly generated Hausdorff spaces with continuous right and left $G$-actions, respectively. Neither action space requires a chosen basepoint.

The two-sided simplicial bar has

$$
B_q(Y,G,X)=Y\times G^q\times X
$$


in degree $q\geq 0$, with a point written $y[g_1,\ldots,g_q]x$. For $q\geq 1$ its faces are

$$
\begin{aligned}
d_0\bigl(y[g_1,\ldots,g_q]x\bigr)&=(yg_1)[g_2,\ldots,g_q]x,\\
d_i\bigl(y[g_1,\ldots,g_q]x\bigr)&=y[g_1,\ldots,g_i g_{i+1},\ldots,g_q]x
\quad(0<i<q),\\
d_q\bigl(y[g_1,\ldots,g_q]x\bigr)&=y[g_1,\ldots,g_{q-1}](g_qx).
\end{aligned}
$$


The degeneracy $s_i$, for $0\leq i\leq q$, inserts $1$ after the first $i$ monoid factors. The two-sided geometric bar $B(Y,G,X)$ is the topological realization of this simplicial space, using compactly generated products and realization topology.

## Depends on

- [Continuous actions in compactly generated spaces](../../../../topological-groups/continuous-monoid-and-group-actions/continuous-monoid-action.md)
- [May’s iterated-loop-space point-set conventions](../../based-spaces-and-maps/homotopy-products-and-retracts/compactly-generated-based-conventions.md)
- [Strong NDR pairs](../../cones-and-suspensions/cofibrations-and-homotopy-pushouts/strong-ndr-pair.md)
- [Geometric realization of simplicial topological spaces](../../../../simplicial-homotopy-theory/quasi-category-foundations/classical-space-models/topological-realization/simplicial-topological-realization.md)

## Sources

- J. Peter May, Classifying spaces and fibrations, Memoirs of the American Mathematical Society 1, no. 155 (1975). — [source edition](https://www.math.uchicago.edu/~may/BOOKS/Classifying.pdf), §7, definition of B•(Y,G,X), its faces and degeneracies, p. 31.
