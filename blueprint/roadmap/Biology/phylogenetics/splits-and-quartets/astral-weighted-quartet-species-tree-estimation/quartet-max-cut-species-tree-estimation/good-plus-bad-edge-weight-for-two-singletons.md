# Good plus bad edge weight for two singletons

This page concerns the normalized quartet graph that one multilabeled gene tree gives for a TREE-QMC subproblem. It asks how the good and bad edge weights between two singleton taxa sum together, in terms of values that the dynamic program stores at the root of the tree.

**Setting.** Let $T$ be a gene tree on $n$ species, rooted arbitrarily at a vertex $r$. Let $\mathcal X$ be the taxon set of a subproblem. Each taxon of $\mathcal X$ is either a *singleton*, which is a single species, or an *artificial taxon*, which represents a set of species. Every leaf of $T$ is relabeled by the taxon of $\mathcal X$ that contains its species, so $T$ is a *multilabeled gene tree*. A lower-case letter such as $x$ denotes a leaf, and the matching capital letter $X$ denotes its label. Each species $z$ has an importance value $I(z)$, and these values sum to one within each taxon. So a singleton species has importance $1$. A quartet $x,y|z,w$ is displayed by $T$ if the restriction of $T$ to those four leaves has that topology.

**Normalized edge weights.** For taxa $X, Y$ with leaves $x, y$, the bad edge weight $\mathcal B[X,Y]$ is the sum of $I(x)I(y)I(z)I(w)$ over the quartets $x,y|z,w$ displayed by $T$ in which $x, y$ are siblings and the labels $X, Y, Z, W$ are all different. The good edge weight $\mathcal G[X,Y]$ is the same weighted sum over the quartets in which $x, y$ are not siblings.

**Root quantities.** $c_0[r]$ is the number of leaves of $T$ labeled by singletons. For an artificial taxon $D$, $c_D[r]$ is the sum of the importance values of the leaves of $T$ labeled by $D$. Then $G_1[r] = \sum_D c_D[r]$ and $G_2[r] = \sum_D c_D[r]^2$, summed over the artificial taxa $D$ that label leaves of $T$. Here $\binom{x}{2} = x(x-1)/2$.

**Lemma.** Let $T$ be a multilabeled gene tree with root $r$. Then for singletons $X, Y$ the sum $\mathcal G[X,Y] + \mathcal B[X,Y]$ is a closed form in root quantities, namely

$$\mathcal G[X,Y] + \mathcal B[X,Y] = \binom{c_0[r] - 2}{2} + \bigl(c_0[r] - 2\bigr)\, G_1[r] + \frac{G_1[r]^2 - G_2[r]}{2}.$$

## Depends on

- [Resolution of a taxon set induced by a tree](../../quartet-support-and-determination-of-trees-by-qu/induces.md)

## Proof depends on

None.

## Sources

- Y. Han and E. K. Molloy, "Improving quartet graph construction for scalable and accurate species tree estimation from gene trees", *Genome Research* (2023), Lemma 2 (Eq. 15). <https://doi.org/10.1101/gr.277629.122> (PMC10538498)
