# Triplets mapped to one subtree-bipartition

This page counts the rooted triplets that a rooted binary tree maps to one of its internal nodes. It asks how that count depends on the sizes of the two taxon sets into which the node splits the taxa below it.

**Setting.** Let $T$ be a rooted binary tree leaf-labelled by a taxon set $X$ with $|X| = n$. A rooted triplet is a rooted binary topology on a three-taxon subset $r \subseteq X$, written $a|bc$ when $b$ and $c$ are siblings. Each internal node $u$ of $T$ defines a subtree-bipartition $x = (X_1 | X_2)$ of the taxa below it: $X_1$ and $X_2$ are the sets of taxa below the two children of $u$. A triplet $a|bc$ is mapped to $x$ when $\{a,b,c\} \subseteq X_1 \cup X_2$ and its topology agrees with the subtree of $T$ below $u$, and every triplet maps to the unique node at which it splits two-versus-one. Let $n_1 = |X_1|$ be the number of taxa in $X_1$ and $n_2 = |X_2|$ the number of taxa in $X_2$. For an integer $m \geq 0$, $\binom{m}{2} = m(m-1)/2$ is the number of pairs of taxa from a set of $m$ taxa.

**Lemma.** With $|X_1| = n_1$, $|X_2| = n_2$, the number of triplets mapped to $x$ is
$$N_T(n_1, n_2) = \binom{n_1}{2} n_2 + \binom{n_2}{2} n_1 = \frac{n_1 n_2 (n_1 + n_2 - 2)}{2}.$$

## Depends on

- [Rooted triplet](../splits-compatibility-ultrametrics-and-upgma/triplet.md)

## Proof depends on

None.

## Sources

- M. Islam, K. Sarker, T. Das, R. Reaz, M. S. Bayzid, "STELAR: a statistically consistent coalescent-based species tree estimation method by maximizing triplet consistency", BMC Genomics 21:136 (2020), Lemma 1 (Eq. 1), <https://doi.org/10.1186/s12864-020-6519-y>, PMCID PMC7011378.
