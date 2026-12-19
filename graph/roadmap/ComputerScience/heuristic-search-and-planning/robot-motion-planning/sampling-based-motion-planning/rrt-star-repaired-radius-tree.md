# Point-goal RRT* with the repaired radius

Let $d\ge 2$ be an integer, $F\subseteq[0,1]^d$ a measurable free set of positive Lebesgue measure, and $s,t\in F$ the start and target. Fix a steering limit $\eta>0$ and a radius coefficient $\gamma\ge 0$. Use Euclidean distance and natural logarithms. For a tree with $m\ge 1$ vertices the search radius is

$$
\rho_m=\min\{\eta,r(m)\},\qquad
r(m)=\gamma\left(\frac{\log m}{m}\right)^{1/(d+1)}.
$$

Start with root $s$ alone. Write $C(v)$ for the sum of edge lengths on the current tree path from $s$ to $v$. A segment passes the collision test if it lies in $F$. The steps below describe a tree run: each accepted insertion gives a fresh vertex, and nearest-vertex ties and scan order are left to the run.

1. Draw a fresh uniform sample $q$ from $F$ and choose a nearest vertex $u$. Steer from $u$ towards $q$ along the segment, travelling at most $\eta$ to a point $w$, taking $w=q$ when $q$ is within reach. If $[u,w]$ fails the collision test, leave the tree unchanged.
2. For a new vertex $w$, form the set $A$ of old vertices at Euclidean distance at most $\rho_m$ from $w$, counting $m$ **before** insertion. The initial parent candidate is $u$, even if it is outside $A$. Scan $v\in A$ with $[v,w]\subseteq F$, replacing the candidate only for a strict improvement in $C(v)+\lVert v-w\rVert$. Attach $w$ to the resulting candidate.
3. Visit the vertices $v\in A$ again. If $[w,v]\subseteq F$ and $C(w)+\lVert w-v\rVert<C(v)$, make $w$ the parent of $v$, removing the old incoming edge. Use the current paths for each comparison.

The output after $n$ iterations is the rooted tree. At zero radius (in particular when $m=1$), the neighbour set for a fresh vertex is empty; the nearest-vertex candidate still applies.

## Depends on

- [Path Problem](../configuration-spaces-for-motion-planning/path-problem.md)
- [Poly Length](../../../not-yet-classified/optimality/poly-length.md)
- [Free Law](../../../not-yet-classified/robust-feasibility/free-law.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../../Probability/foundations/probability-measures/probability-measure-map.md)

## Proof depends on

None.

## Sources

- K. Solovey, L. Janson, E. Schmerling, E. Frazzoli and M. Pavone, *Revisiting the Asymptotic Optimality of RRT\**, ICRA 2020, [accepted manuscript](https://par.nsf.gov/servlets/purl/10192531), §II.A, Definition 1 (setting and length), §II.B, Algorithm 2 and Remark 1 (tree and steering), §IV, equation (2) (radius) and §IV.A, proof of Lemma 1 (steering within reach).
