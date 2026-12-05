# Local products for smooth proper submersions

A submersion looks like a projection near each point of its source. A bundle chart must do more: it must account for every point above a single neighbourhood in the base. Properness prevents extra sheets from entering that neighbourhood from outside a tube around the central fibre. Horizontal lifts then give smooth coordinates on the entire inverse image.

Let $p:E\to B$ be a smooth submersion of finite-dimensional, Hausdorff, second-countable real smooth manifolds without boundary. Write $F_b=p^{-1}(\{b\})$, with its regular-fibre smooth structure. Properness means that $p^{-1}(K)$ is compact for every compact $K\subset B$. The compactness of the fibres separately does not suffice: consider Paulin's cubic $x\mapsto x^3-3x$ on the real line with $-1$ and $1$ removed. The derivative never vanishes there. Over $2$ the only point is $2$, since $x^3-3x-2=(x-2)(x+1)^2$. For values just below $2$ there is one root on each of the three monotonicity intervals. Two sheets approach the missing point $-1$; no product with the singleton central fibre can contain them.

## Expansion

- **Shrinking to whole fibres.** For a continuous proper map between these manifolds, each open set $W$ containing $F_b$ contains $p^{-1}(U)$ for some open neighbourhood $U$ of $b$. Indeed, the map is closed: over a compact neighbourhood of any base point, the image of a closed subset of the source is locally the image of a compact set. Thus one may take $U=B\setminus p(E\setminus W)$. The cubic shows why compactness of one fibre cannot justify this step, even when every other fibre is compact too.
- **Transport along a path.** For proper $p$, choose any smooth complement to $\ker dp$ in $TE$. Every piecewise smooth path on a compact interval has a unique horizontal lift through each prescribed starting point over its initial value. On each smooth piece invert $dp$ on the complement to obtain the lift equation. The lift stays in the compact inverse image of the path image, so continuation reaches the endpoint. For a smooth family of paths with smoothly varying compatible starting points, the lift is jointly smooth in time and the family parameter. Reversal gives the inverse of the endpoint diffeomorphism. This diffeomorphism can depend on both the path and the splitting.
- **Local product over the base.** For proper $p$ and $b\in p(E)$ there is a coordinate box $U$ about $b$ and a diffeomorphism $U\times F_b\to p^{-1}(U)$ over $U$ that sends $(b,e)$ to $e$. Centre the coordinates at $b$. Multiply each coordinate field by a smooth cutoff equal to one near the closed box and compactly supported inside the chart, then extend by zero. The horizontal lifts have compact support by properness, hence complete smooth flows. For $y\in U$, flow from $e$ for time $y_1$ in direction one, then for time $y_2$ in direction two, and so on. The projected coordinate segments stay in the box and end at $y$. Starting instead at **any** point above $y$, undo the last flow first, with negative time, and continue in reverse order. This reaches $F_b$ and gives a smooth two-sided inverse by cancellation, without requiring the lifted fields to commute.

The image is open by the submersion charts and closed by properness. Thus each component it meets is covered, and path transport there identifies all its fibres with any one model fibre. Surjectivity gives nonempty fibres everywhere. No connectedness or orientation of the fibre, compactness of the total space, or principal group action is required; the charts need not give a global product.

## Notes

**Finite differentiability, without losing a derivative.** Let $p:E\to B$ be a proper surjective $C^r$ submersion of finite-dimensional real $C^r$ manifolds without boundary, Hausdorff and second countable, with $1\le r<\infty$. Fix $b\in B$. The compact regular fibre $F=p^{-1}(b)$ has its induced $C^r$ structure. We will keep $p$ itself as the base coordinate. In base coordinates centred at $b$, write $f$ for $p$ with values in $\mathbb R^n$.

Give the source a compatible smooth structure (Paulin, Theorem 2.12). This leaves $f$ and the inclusion of $F$ of class $C^r$; it does **not** make $f$ smooth. At each $a\in F$ choose a right inverse of $df_a$. Extend its $n$ columns as constant vector fields in a smooth source chart. On a smaller chart the resulting frame map $L_x:\mathbb R^n\to T_xE$ satisfies $\|df_x L_x-I\|<1/2$, by continuity. Use a smooth partition of unity for these charts on a neighbourhood of $F$. The weighted sum $L$ satisfies the same bound, so $df_x L_x$ is invertible. Its columns are smooth transverse fields; they need not lift the coordinate fields exactly.

Choose a smooth auxiliary metric there. Near $F\times\{0\}$ set

$$
T(x,t)=\exp_x(L_x t),\qquad dT_{(x,0)}(v,s)=v+L_x s.
$$

This map is $C^r$, and its differential is invertible there because $T_xF=\ker df_x$. It is the inclusion on the zero slice. A local diffeomorphism injective on a compact set is injective on some neighbourhood of that set: otherwise distinct pairs with equal images can be chosen at distances tending to zero from the set; subsequences converge to points of the set with equal images, hence to the same point, contradicting local injectivity. Thus $T$ gives an open tube and a $C^r$ retraction $\pi=\operatorname{pr}_F\circ T^{-1}$ onto $F$. No nearest-point regularity for a $C^1$ fibre is being assumed.

Now $(p,\pi)$ is $C^r$. On $F$ its differential is invertible: $dp$ is onto and $d\pi$ is the identity on its kernel $TF$. It sends $x\in F$ to $(b,x)$. The same compact-set argument makes it a diffeomorphism from an open neighbourhood $W$ of $F$ onto an open neighbourhood of $\{b\}\times F$. Compactness of $F$ puts $U_0\times F$ inside that image for some open $U_0\ni b$. Properness, a separate step, puts $p^{-1}(U)$ inside $W$ after shrinking to $U\subset U_0$ (exclude the closed set $p(E\setminus W)$). Consequently

$$
(p,\pi):p^{-1}(U)\;\xrightarrow{\ C^r\ }\;U\times F
$$

is a diffeomorphism over $U$, also for $r=1$. Without properness the construction still gives a product onto an open neighbourhood of the compact fibre, not necessarily onto the whole preimage. This proof concerns the bundle charts, not the regularity of transport for a prescribed connection.

## Depends on

- [Submersion charts from a surjective differential](submersion-at-of-surjective-mfderiv.md): in these charts a fibre is a coordinate slice with its induced smooth structure.

## Proof depends on

- [Smooth partitions of unity](../partition-of-unity-existence.md) combine local right inverses of the differential into a smooth splitting: their weighted sum is still a right inverse.
- [Compact escape for a maximal solution in coordinates](../../../Analysis/ordinary-differential-equations/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md) is the local continuation principle. On a manifold, smooth local flows in charts agree by uniqueness; a compact set is covered by finitely many flow neighbourhoods with a common positive existence time. For a smooth path family one includes time and the constant family parameter in the local equation.

## Sources

- Frédéric Paulin, [*Groupes et géométries*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf#page=137), §2.1, Theorem 2.1 and Lemma 2.2, pp. 137–140: the smooth theorem and its construction by related fields. The [20 October lecture](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/NotescoursGroupGeo20oct26.pdf#page=2), handwritten p. 19 (PDF leaf 2), states the theorem without proof.
- Frédéric Paulin, [*Géométrie différentielle élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=80), §3.6, p. 80 (cubic and Theorem 3.5); [E.88](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=118), p. 118; [solution](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=134), pp. 134–135. Part (3) asks for the whole inverse image from one compact fibre; the solution constructs a tube in the source. The cubic disproves that stronger step, not the proper-submersion conclusion in part (4). The exercise starts with $C^{r+1}$ data and uses $C^r$ fields; the written solution treats the smooth case. This flow argument does not give the same-order conclusion in the Notes.
- Ivan Kolář, Peter W. Michor and Jan Slovák, [*Natural Operations in Differential Geometry*](https://www.mat.univie.ac.at/~michor/kmsbookh.pdf#page=80), Lemma 9.2, p. 77 (PDF leaf 80): a family of lifted translations gives fibre charts on a connected base.
- Bjørn Ian Dundas, [*Differential Topology*](https://margalit.droppages.net/classes/math6452Fall2019/Dundas.pdf#page=144), 2013, §§8.2–8.3, pp. 144–148 (smooth flow and compact escape); [§9.5](https://margalit.droppages.net/classes/math6452Fall2019/Dundas.pdf#page=165), Theorem 9.5.6 and Lemma 9.5.8, pp. 165–168 (ordered coordinate lifts and their inverse).
- Tau Ceti Project, [*Smooth principal bundles, connections, and holonomy*, B1.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/SmoothBundlesConnections/README.md#L750-L781): the componentwise model-fibre formulation.
- Paulin, [*Géométrie différentielle élémentaire*, Theorem 2.12, p. 21](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=21), supplies the compatible smooth structure. [*Variétés différentielles*, Theorem 2.5, p. 50 (right half of spread 25)](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/polyPaulin2018.pdf#page=25), admits the same-order statement. The transverse-tube proof above is independent of the exercise hint.
- J. L. Cisneros-Molina and A. Menegon, [*Milnor fibration theorem for differentiable maps*](https://doi.org/10.1007/s40687-024-00431-4), §6, Theorem 6.3: the connection argument gives $C^{\ell-1}$ local charts for a proper $C^\ell$ submersion, $2\le\ell\le\infty$. This is a weaker finite-order conclusion, not a counterexample.
