# Splitting a fixed chain at its first edge

Let $X\to P$ be conically stratified, and let $\mathbf a=(a_0\leq\cdots\leq a_n)$ with $n\geq2$. Restriction induces a trivial Kan fibration

$$D_X(\mathbf a)\longrightarrow D_X(a_0\leq a_1)\times_{\operatorname{Sing}(X_{a_1})}D_X(a_1\leq\cdots\leq a_n).$$

The product here is a strict pullback of Kan complexes and also computes the homotopy pullback. The maps to the common stratum are the last vertex of the first edge and the first vertex of the tail.

## Depends on

- [Fixed-chain exit simplex space](fixed-chain-space.md)
- [Conical stratification](../conical-stratification.md)

## Proof

Let $J$ be the union of the first edge with the tail simplex inside $\Delta^n$. As a map into the join $\Delta^{\{0,1\}}\star\Delta^{\{2,\ldots,n\}}$, the inclusion of $J$ is the pushout-join of the right anodyne vertex inclusion $\{1\}\hookrightarrow\Delta^{\{0,1\}}$ and the monomorphism $\varnothing\hookrightarrow\Delta^{\{2,\ldots,n\}}$. The pushout-join is inner anodyne. Since the two pieces meet only at vertex $1$, mapping $J$ into the exit-path object over the fixed label gives exactly the displayed strict pullback. The fixed-label mapping lifting theorem gives the trivial Kan fibration; the vertex evaluations there are Kan fibrations and justify the homotopy-pullback calculation on the right.

## Proof depends on

- [Kan lifting for fixed-label mapping spaces](fixed-chain-kan.md)

## Sources

- Jacob Lurie, [*Higher Topos Theory*](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), corrected 2012 edition, Lemma 2.1.2.3 for the inner anodyne pushout-join.
- Jacob Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, the upper comparison in the proof of Proposition A.7.9, applied to the first edge and the remaining chain.
