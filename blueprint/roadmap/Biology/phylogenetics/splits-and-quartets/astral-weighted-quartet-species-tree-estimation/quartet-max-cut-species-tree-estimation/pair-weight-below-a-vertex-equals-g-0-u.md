# Pair weight below a vertex equals g_0[u]

This page concerns one gene tree whose leaves are relabeled by the taxa of a TREE-QMC subproblem. Each species carries an importance value. The question is how the total importance weight of pairs of differently labeled leaves below a vertex relates to a quantity stored by the dynamic program over the tree.

**Setting.** Let $T$ be an unrooted gene tree on $n$ species, rooted arbitrarily. Let $\mathcal X$ be the taxon set of a subproblem. Each taxon of $\mathcal X$ is either a *singleton*, which is a single species, or an *artificial taxon*, which represents a set of species. Every leaf of $T$ is relabeled by the taxon of $\mathcal X$ that contains its species, so $T$ becomes multilabeled. A lower-case letter such as $z$ denotes a leaf, and the matching capital letter $Z$ denotes its current label. Each species $z$ has an importance value $I(z)$, and these values sum to one within each taxon. So a singleton species has importance $1$.

**Notation.** For a vertex $u$, $L(u)$ is the set of leaves below $u$. The sum $\sum_{z \ne w \in L(u)}$ runs over unordered pairs of leaves $z, w \in L(u)$ whose labels $Z$ and $W$ are different. At each vertex $v$, the dynamic program stores the following values, computed by a postorder traversal:

- $c_0[v]$ is the number of leaves below $v$ labeled by singletons.
- $c_D[v] = \sum_{m \in L(v),\, M = D} I(m)$ is the sum of the importance values of the leaves below $v$ labeled by the artificial taxon $D$.
- $A(v)$ is the set of artificial taxa that label leaves below $v$, and $G_1[v] = \sum_{D \in A(v)} c_D[v]$ and $G_2[v] = \sum_{D \in A(v)} c_D[v]^2$.
- $g_0[v]$ is the modified binomial coefficient that adds the three ways to choose two differently labeled leaves below $v$: two singletons, one singleton and one leaf of an artificial taxon, and two leaves of different artificial taxa. So $g_0[v] = \binom{c_0[v]}{2} + c_0[v]\, G_1[v] + \tfrac{1}{2}\bigl(G_1[v]^2 - G_2[v]\bigr)$, where $\binom{x}{2} = x(x-1)/2$.

**Lemma.** In a gene tree $T$ as above, the total weight of taxon pairs below a vertex $u$, $\sum_{z \ne w \in L(u)} I(z) I(w)$, is a single dynamic-programming quantity $g_0[u]$. That is, for every internal vertex $u$ of $T$,

$$\sum_{z \ne w \in L(u)} I(z)\, I(w) = g_0[u].$$

## Depends on

None.

## Proof depends on

None.

## Sources

- Y. Han and E. K. Molloy, "Improving quartet graph construction for scalable and accurate species tree estimation from gene trees", *Genome Research* (2023), Lemma 1 (Eq. 14). <https://doi.org/10.1101/gr.277629.122> (PMC10538498)
