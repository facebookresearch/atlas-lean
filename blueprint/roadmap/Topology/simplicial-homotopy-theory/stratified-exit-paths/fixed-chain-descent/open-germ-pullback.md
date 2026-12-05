# Open restriction of exit-path germs

Let $U\subseteq X$ be open in a poset-stratified space, with the induced stratification, and let $a\leq b$. The natural square

$$\begin{array}{ccc}G_{a\leq b}(U)&\longrightarrow&G_{a\leq b}(X)\\ \downarrow &&\downarrow\\ \operatorname{Sing}(U_a)&\longrightarrow&\operatorname{Sing}(X_a)\end{array}$$

is a strict pullback of simplicial sets. If $X$ is conically stratified, this also computes the homotopy pullback: the right vertical map is a Kan fibration.

## Depends on

- [Germs of exit paths](exit-path-germs.md)
- [Conical stratification](../conical-stratification.md)

## Proof

In simplicial degree $m$, a representative of a germ with initial image in $U_a$ maps the compact set $|\Delta^m|\times\{0\}$ into $U$. By continuity and compactness, some interval $[0,\delta]$ works uniformly over the whole parameter simplex for the restricted image to stay in $U$. This constructs the inverse to the comparison with the degreewise pullback. The inverse is independent of the radius and representative, since any equality of germs in $X$ between maps into $U$ is also an equality in $U$. Operators commute with restriction of representatives. In the conical case, use the Kan fibration of initial evaluation and the Kan complexes of the two strata.

## Proof depends on

- [Initial evaluation of exit-path germs](germ-initial-evaluation.md)
- [Fibres of the exit-path simplicial set](../exit-path-stratum-fibre.md)

## Sources

- Jacob Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, Definition A.7.6 and the lower square of the edge case in the proof of Proposition A.7.9. The compactness argument identifies this lower square before any homotopy comparison.
