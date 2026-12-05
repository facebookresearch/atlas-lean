# Passage from an exit edge to its germ

Let $X\to P$ be a poset-stratified space and $a\leq b$. Taking the germ at the initial point defines a weak homotopy equivalence

$$D_X(a\leq b)\longrightarrow G_{a\leq b}(X).$$

This does not assume the stratification conical. The map is natural for maps over $P$.

## Depends on

- [Path families over a fixed exit edge](fixed-edge-path-family.md)
- [Germs of exit paths](exit-path-germs.md)

## Proof

Let $E_\epsilon$ be the path-family simplicial set with time interval $[0,\epsilon]$. Restriction $E_\epsilon\to E_\delta$ for $0<\delta<\epsilon$ is a pullback of evaluation at the initial vertex of $\operatorname{Sing}(X_b)^{\Delta^1}$. Indeed, a family on the larger interval is a family on $[0,\delta]$ glued at $\delta$ to a family with values in $X_b$ on $[\delta,\epsilon]$. The evaluation is a trivial Kan fibration: $\operatorname{Sing}(X_b)$ is Kan and the initial vertex inclusion into the interval simplex is anodyne in the Kan model structure. Hence the interval restriction is a trivial Kan fibration.

The germ simplicial set is the degreewise colimit over the sequence of radii $1,\frac12,\frac14,\ldots$, ordered by shrinking. For any lifting problem against $\partial\Delta^m\hookrightarrow\Delta^m$ for $E_1\to G_{a\leq b}(X)$, the target simplex and the finite boundary compatibility hold at a common radius in this sequence. Lift there using the trivial Kan fibration from $E_1$. Thus the map is, in fact, a trivial Kan fibration; the weak homotopy equivalence follows. The path-family identification gives $E_1=D_X(a\leq b)$.

## Proof depends on

- [Fibres of the exit-path simplicial set](../exit-path-stratum-fibre.md), for the Kan singular complexes of the strata.

## Sources

- Jacob Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, Lemma A.7.7 and its exponential evaluation argument. The finite boundary argument makes explicit the passage from the fixed radii to the germ colimit.
- Jacob Lurie, [*Higher Topos Theory*](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), corrected 2012 edition, Remark 2.1.2.8 and the Kan model structure in §A.2.7, for ordinary anodyne maps and mapping into a Kan complex.
