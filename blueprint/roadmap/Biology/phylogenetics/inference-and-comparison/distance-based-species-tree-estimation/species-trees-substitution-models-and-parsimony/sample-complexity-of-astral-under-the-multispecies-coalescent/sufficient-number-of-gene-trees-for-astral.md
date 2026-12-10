# Sufficient number of gene trees for ASTRAL

This page asks how many independent, error-free gene trees under the multispecies coalescent are enough for exact ASTRAL to return the true species tree with high probability. The answer depends on the number of leaves and on the shortest branch length.

Let a species tree on $n$ leaves have shortest branch length $f$ (in coalescent units) when viewed as an unrooted tree, the two root branches merged into one, and let $m$ unrooted gene trees be drawn independently under the multispecies coalescent and observed without error. **ASTRAL\*** is the exact version of ASTRAL: it returns an unrooted species tree maximizing the total number of gene-tree quartets it displays (the sum, over all $\binom{n}{4}$ four-taxon subsets, of the number of gene trees whose induced quartet agrees with it). Here $\binom{n}{4}$ is the number of four-taxon subsets of the $n$ leaves, $\epsilon$ is an allowed error probability, $\log$ is the natural logarithm and $e$ is its base.

**Theorem.** (Upper bound) If $f < \log\sqrt2$, then for every $\epsilon > 0$ ASTRAL\* returns the true species tree with probability at least $1 - \epsilon$ whenever
$$
m > \frac{9}{2}\,\log\!\Big(\frac{4\binom{n}{4}}{\epsilon}\Big)\,\frac{1}{(1 - e^{-f})^2}.
$$

## Expansion

Under the multispecies coalescent the gene quartet matching the species quartet has probability $1 - \tfrac23 e^{-f_q}$ and each of the two alternatives $\tfrac13 e^{-f_q}$, where $f_q$ is the length of the quartet's internal path, so the gap between the true and each wrong quartet is $1 - e^{-f_q} \ge 1 - e^{-f}$. Hoeffding's inequality and a union bound over the $\binom{n}{4}$ quartets give the upper bound: with that many genes every quartet's empirical frequencies are within the needed margin, and a combinatorial argument over the bipartitions near each short branch shows the quartet-score maximizer is then the true tree. Since $1 - e^{-f} \approx f$ for small $f$, the sufficient number of genes is of order $f^{-2}\log n$.

## Sources

- Shubhanshu Shekhar, Sebastien Roch, Siavash Mirarab, "Species Tree Estimation Using ASTRAL: How Many Genes Are Enough?", IEEE/ACM Transactions on Computational Biology and Bioinformatics 15 (2018), 1738–1747, <https://doi.org/10.1109/tcbb.2017.2757930>. Published version of arXiv:1704.06831, cited next; locators there refer to the arXiv version.
- Shubhanshu Shekhar, Sebastien Roch, Siavash Mirarab, "Species tree estimation using ASTRAL: how many genes are enough?", arXiv (2017). Theorem 2.1. <https://doi.org/10.48550/arXiv.1704.06831>
