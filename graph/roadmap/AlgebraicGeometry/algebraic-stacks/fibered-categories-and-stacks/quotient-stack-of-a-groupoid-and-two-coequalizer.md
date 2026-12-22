# Quotient stack of a groupoid in algebraic spaces and its 2-coequalizer property

The quotient stack $[U/R]$ of a groupoid $(U, R, s, t, c)$ in algebraic spaces over $(\mathrm{Sch}/S)_{\mathrm{fppf}}$ is the stackification of the pre-quotient category fibered in groupoids $[U/_p R]$, and it acts as a 2-coequalizer of $s, t \colon \mathcal{S}_R \rightrightarrows \mathcal{S}_U$ in the 2-category of stacks in groupoids.

Let $S$ be a scheme and let $(U, R, s, t, c)$ be a groupoid in algebraic spaces over a base algebraic space $B$ over $S$, with source and target $s, t \colon R \to U$ and composition $c \colon R \times_{s, U, t} R \to R$. For each $S$-scheme $T$, $(U(T), R(T), s, t, c)$ is a groupoid, yielding a category fibered in groupoids $[U/_p R] \to (\mathrm{Sch}/S)_{\mathrm{fppf}}$. Its **quotient stack** $[U/R] \to (\mathrm{Sch}/S)_{\mathrm{fppf}}$ is the stackification of $[U/_p R]$.

**Theorem (2-coequalizer property).** The canonical $1$-morphism $q \colon \mathcal{S}_U \to [U/R]$ and canonical $2$-arrow $\alpha \colon q \circ s \Rightarrow q \circ t$ satisfy the groupoid cocycle identity and form a $2$-coequalizer in the following sense: given any stack in groupoids $\mathcal{X}$ over $(\mathrm{Sch}/S)_{\mathrm{fppf}}$, a $1$-morphism $f \colon \mathcal{S}_U \to \mathcal{X}$, and a $2$-isomorphism $\beta \colon f \circ s \Rightarrow f \circ t$ satisfying

$$\beta \star \mathrm{id}_c = (\beta \star \mathrm{id}_{\mathrm{pr}_0}) \circ (\beta \star \mathrm{id}_{\mathrm{pr}_1}),$$

there exists a $1$-morphism $\bar{f} \colon [U/R] \to \mathcal{X}$ making the diagram $2$-commute with $f$ and $\beta$.

## Depends on

- [Stackification of categories fibered in groupoids](stackification-of-categories-fibered-in-groupoids.md)
- [The 2-Yoneda lemma for fibered categories](two-yoneda-lemma-for-fibered-categories.md)
- [The fppf topology on schemes](../../grothendieck-topologies/zariski-flat-and-quasi-compact-topologies/fppf-topology-on-schemes.md)
- [Algebraic Space Over](../fppf-stacks-atlases-and-small-sites/general-stack-geometry/algebraic-space-over.md)

## Proof depends on

- [Stackification of categories fibered in groupoids](stackification-of-categories-fibered-in-groupoids.md)
- [The 2-Yoneda lemma for fibered categories](two-yoneda-lemma-for-fibered-categories.md)
- [Equivalence criteria for categories fibered in groupoids and stacks](equivalence-criteria-for-stacks-in-groupoids.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Definition ([Tag 044Q](https://stacks.math.columbia.edu/tag/044Q)) and Lemma ([Tag 044U](https://stacks.math.columbia.edu/tag/044U)).
- G. Laumon and L. Moret-Bailly, [*Champs algébriques*](https://doi.org/10.1007/978-3-540-24899-6), Ergebnisse der Math. 39, Springer, 2000, Proposition 3.4.3.
