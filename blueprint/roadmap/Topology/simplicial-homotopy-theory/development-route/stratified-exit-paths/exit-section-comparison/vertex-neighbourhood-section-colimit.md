# The colimit of section spaces around the vertex

Let $X\to P$ be a paracompact Hausdorff stratified space with an open $F_\sigma$ conical chart $V\simeq Z\times C(Y)$, and let $M\to S_X=\operatorname{Sing}_P(X)$ be a left fibration. Index the neighbourhoods $W$ of the whole vertex section $Z$ with $W\subseteq V$ and $W\in\mathcal B(X)$ by reverse inclusion. Then restriction to $Z$ induces an equivalence of spaces

$$\operatorname*{colim}_{W\supseteq Z}\Psi_X(M)(W)\longrightarrow\operatorname{Map}_{/S_X}(\operatorname{Sing}(Z),M).$$

The target is computed with the actual vertex inclusion into $S_X$. This statement is about a neighbourhood colimit of presheaf values, not an identification of a sheaf inverse image.

## Depends on

- [The exit-path section presheaf](exit-section-presheaf.md)
- [Open Fσ conical charts](../constructible-sheaf-inputs/open-fsigma-conical-charts.md)

## Proof

The chart is paracompact and the vertex section is closed in it, so $Z$ is paracompact. The radial neighbourhoods $V_g$ are final for reverse inclusion: under each $W$ the comma category consists of the radial neighbourhoods contained in $W$. It is nonempty by the radial-neighbourhood result, and pairwise minima give common refinements, so its nerve is weakly contractible. Each belongs to $\mathcal B(X)$: it is a cozero subset of $V$, defined by the strict inequality between the continuous radius and $g$, hence $F_\sigma$ in $V$ and therefore in $X$. Radial neighbourhoods are nonempty as an indexing family, and minima refine any finite collection, so their reverse-inclusion poset is filtered. The restrictions to the vertex are a natural pointwise equivalence from this diagram to the constant diagram at the displayed target. A filtered poset has contractible nerve, so taking that colimit gives the desired equivalence.

## Proof depends on

- [Radial neighbourhoods of a cone vertex section](../constructible-sheaf-inputs/radial-cone-neighbourhoods.md)
- [Sections on a radial neighbourhood restrict to the vertex](radial-section-restriction.md)

## Sources

- Jacob Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, proof of Lemma A.9.9, for the radial calculation; Lemma A.5.12 and Remark A.5.13 for the cofinal system.
- Jacob Lurie, [*Higher Topos Theory*](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), corrected 2012 edition, Theorem 4.1.3.1 and §5.3.1, for cofinality and the contractibility of a filtered index. No use of the separate sheaf pullback statement in Corollary 7.1.5.6 is required.
- Jacob Lurie, [*Higher Topos Theory*](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), corrected 2012 edition, Theorem 4.1.3.1, applied to the radial-neighbourhood inclusion of index categories, and Lemma 5.3.1.18 for contractibility of the resulting filtered comma categories. Lemma 7.1.5.7, proof pp. 706–707, supplies the weighted bound used to choose their refinements.
