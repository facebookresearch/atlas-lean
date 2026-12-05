# The exit-path inner fibration

For any conically $P$-stratified topological space, the projection

$$\operatorname{Sing}_P(X)\longrightarrow N(P)$$

is an inner fibration: given $n\geq2$, $0<i<n$, a label chain represented by $\Delta^n\to N(P)$ and a map from $\Lambda_i^n$ over that chain, there is a lift on $\Delta^n$ over the same chain. In particular $\operatorname{Sing}_P(X)$ is a quasi-category since the nerve of a poset is a quasi-category. There is no ascending-chain, paracompactness or local-singular-shape hypothesis here; those conditions belong to the constructible-sheaf comparison, not this horn-filling theorem.

## Depends on

- [Conical stratification](conical-stratification.md)
- [Exit-path simplicial set](exit-path-simplicial-set.md)
- [Quasi-categories and inner horn fillers](../quasi-category.md)

## Proof

Work over the finite chain of labels of the supplied simplex, not over a finite replacement of the whole stratification. Restricting the space to these strata restricts conical charts by restricting their links. Induct on the number of labels of the chain. The one-label case is the Kan property of the singular complex of the stratum.

Let $p$ be the final vertex index with the lowest label, and put $q=n-p-1$. Write the realized simplex as the join of its first $p+1$ vertices and its last $q+1$ vertices. The join cylinder is $|\Delta^p|\times|\Delta^q|\times[0,1]$, collapsing the unused factor at each end. For $i>p$, the prescribed sides come from $|\partial\Delta^p|\times|\Delta^q|$ and $|\Delta^p|\times|\Lambda^q_{i-p-1}|$. Subdivide the first simplex so that its pieces at the low end lie in conical charts, and extend one piece at a time relative to the already prescribed sides and ends. For $i\le p$, the sides instead use $|\Lambda_i^p|\times|\Delta^q|$ and $|\Delta^p|\times|\partial\Delta^q|$. Use $|\Delta^p|\cong|\Delta^{p-1}|\times[0,1]$ carrying the horn to the bottom, subdivide into prisms, and extend in order from the bottom.

On each piece, the positive part of the join coordinate has only higher labels. Over a closed subinterval away from zero, the supplied side homotopy is an equivalence of diagrams: component paths stay in individual strata, so the inductive quasi-category and the fibre criterion apply. Lift that equivalence along restriction from the piece to its prescribed sides, keeping the upper endpoint fixed. In the chosen conical chart, the source's relative compression moves the lower endpoint of this extension into the chart. Extend the link coordinate on the remaining positive interval by the same lifting of equivalences, applied successively to intervals tending to zero. Extend the $Z$ and nonnegative radial coordinates across the closed interval by the relative retraction in the prism, increasing the radius off the prescribed data to make it positive away from the low end. At the low end the radius is zero, so continuity there uses the uniform apex neighbourhoods and does not require a limiting link coordinate. The local extensions agree on the prescribed faces and descend to the join, giving the lift over the original chain. The two relative compressions and the prism induction are given in the source proof, cases (a) and (b).

## Proof depends on

- [Stratified realization–singular adjunction](stratified-realization-singular-adjunction.md)
- [Fibres of the exit-path simplicial set](exit-path-stratum-fibre.md)
- [Equivalences between exit paths](exit-path-equivalence-criterion.md)
- [Quasicategory cores, equivalences and lifting](../development-route/quasicategory-core-equivalences.md), for pointwise equivalences of diagrams and lifting equivalences along restriction.

## Sources

- Peter J. Haine, [*On the homotopy theory of stratified spaces*](https://doi.org/10.24033/asens.2576), Annales scientifiques de l'École normale supérieure 57 (2024), 351–384, §1.2.8 and Proposition 2.2.4(2.2.4.2–3), which together give the relative assertion using the Kan fibres of §1.2.7.
- Jacob Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, Theorem A.6.4(1–2), pp. 1428–1434, for the direct relative horn proof.
- Jacob Lurie, [*Higher Topos Theory*](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Princeton University Press, 2009, corrected 2012 edition, Propositions 1.1.2.2 and 2.3.1.5 for the nerve and relative horn criterion; Proposition 3.1.2.1(2) applied over a point and Proposition 2.4.1.5 for pointwise equivalences of diagrams.
