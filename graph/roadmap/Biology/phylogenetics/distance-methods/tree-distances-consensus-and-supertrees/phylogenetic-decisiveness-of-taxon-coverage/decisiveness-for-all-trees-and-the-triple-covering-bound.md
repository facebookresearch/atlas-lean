# Decisiveness of taxon coverage for all trees and the triple-covering bound

Let $X$ be a set of $n \ge 4$ taxa and let $\mathcal S = \{Y_1, \dots, Y_k\}$ be a **pattern of taxon coverage**: $Y_j \subseteq X$ is the set of taxa with data for locus $j$, $n_j = |Y_j|$ (the pattern may be empty, and the $Y_j$ need not cover $X$). For a binary phylogenetic $X$-tree $T$ and $Y \subseteq X$ with $|Y| \ge 2$, the induced subtree $T|_Y$ is the binary phylogenetic $Y$-tree whose splits are the restrictions to $Y$ of the splits of $T$ with both sides nonempty; for $|Y| < 2$, $T|_Y = T'|_Y$ is taken to hold.

- $\mathcal S$ is **decisive for** a binary tree $T$ if every binary phylogenetic $X$-tree $T'$ with $T'|_{Y_j} = T|_{Y_j}$ for all $j$ equals $T$.
- $\mathcal S$ is **phylogenetically decisive for all trees** if, for all binary phylogenetic $X$-trees $T, T'$, $T|_Y = T'|_Y$ for every $Y \in \mathcal S$ implies $T = T'$.

Only binary trees are compared. For $n \ge 4$ this agrees with asking that $T$ be the only phylogenetic $X$-tree, binary or not, that displays the $T|_{Y_j}$, with $X$ the union of the loci; for $n \le 3$ it does not, since any two binary trees are then equal.

**Necessary condition (triples).** If $\mathcal S$ is decisive for all trees, then every 3-subset of $X$ is contained in some $Y_j$.

**Sufficient condition (a reference taxon).** If $x_0 \in X$ and every 4-subset of $X$ containing $x_0$ lies in some $Y_j$, then $\mathcal S$ is decisive for all trees. The taxon $x_0$ need not lie in every $Y_j$.

**Theorem 1 (locus-number lower bound).** If $\mathcal S$ is phylogenetically decisive for all trees, then

$$\sum_{j=1}^{k} \binom{n_j}{3} \;\ge\; \binom{n}{3}.$$

In particular, if every $n_j \le m$, then $k \binom{m}{3} \ge \binom{n}{3}$ (also for $m < 3$), roughly $(n/m)^3$ loci, and if every $n_j = 4$, then $4k \ge \binom{n}{3}$.

## Depends on

- [An unrooted binary tree is determined by its quartets](../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/iso-of-displays-quartet-iff.md)

## Expansion

If some triple $\{a, b, c\}$ lies in no $Y_j$, take a tree $T$ containing the pendant subtree $((a,b),c)$ and replace it by $((a,c),b)$ to obtain $T' \ne T$; every induced subtree $T|_{Y_j}$ misses at least one of the three and is unchanged, so decisiveness fails (this is Lemma 6.2.1 of Humphries, as cited in the source). Hence the $\sum_j \binom{n_j}{3}$ triples covered by the loci must include all $\binom{n}{3}$ triples, which is Theorem 1. For the sufficient condition, two binary trees $T, T'$ with the same induced subtrees on the loci agree on every quartet containing $x_0$, since each such 4-set lies in a locus; a binary tree is determined by its quartets containing one taxon, so $T = T'$.

## Remarks

The source's claims beyond the statement above.

- Four-block criterion (Methods, "Context 1: Taxon coverage is fixed a priori"): "Steel and Sanderson [44] established exact conditions for when a pattern of taxon coverage, S, is decisive for all (unrooted) trees. Briefly, for every four-element partition of the label set, there must be a quadruple of taxa in some set in S such that each element of the quadruple is found in a different element of the partition."
- A single tree (same section): "A similar necessary condition holds for decisiveness for a given tree. Since ι(T_j) is at most the number of leaves of T_j minus 3 it follows that if S = {Y_1,..., Y_k} is phylogenetically decisive for T then: $\sum_{j=1}^{k} (n_j - 3) \ge n - 3$; (2)"
- Quadruples (Methods, "Definitions"): "for every binary phylogenetic tree T, there is a set S of just n - 3 quadruples (set of four taxa) for which S is decisive for T [47] but any set of quadruples that is decisive for all trees must have size that is at least cubic in n (this follows from Theorem 1, below)".
- Rooted trees (Methods, "Definitions"): "Rather than defining the notions that follow for both rooted and unrooted phylogenetic trees separately, we will define them just for unrooted trees; the analogous definitions for rooted trees follow immediately by regarding any rooted tree on a set of n taxa as an unrooted phylogenetic tree on n +1 taxa, the additional taxon being some fixed reference outgroup (real or hypothetical)."
- Approximate loci counts (Methods, "Context 1"): "Roughly speaking, if some fraction of taxa, f = m/n, is present for each locus, then we need at least (1/f)^3 loci for decisiveness for all trees, while at least (1/f) loci are required for decisiveness for a given tree."

## Sources

- M. J. Sanderson, M. M. McMahon, M. Steel, "Phylogenomics with incomplete taxon coverage: the limits to inference", BMC Evolutionary Biology 10:155 (2010), Methods ("Definitions" and "Context 1: Taxon coverage is fixed a priori": Theorem 1, Inequalities (1)-(3)) and the Appendix proof of Theorem 1, <https://doi.org/10.1186/1471-2148-10-155>, PMCID PMC2897806.
- P. J. Humphries, *Combinatorial aspects of leaf-labelled trees*, PhD thesis, University of Canterbury (2008), Lemma 6.2.1 (reference [48] of the paper).
