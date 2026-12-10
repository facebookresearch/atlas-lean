# Four-taxon lower bound for ASTRAL

This page asks how few gene trees make exact ASTRAL likely to fail on a species tree with only four leaves. The gene trees are independent and error-free under the multispecies coalescent, and the internal branch of the quartet is short.

Let a species tree on $n = 4$ leaves have, as an unrooted quartet, a single internal branch of length $f$ (in coalescent units), the two root branches merged into one, and let $m$ unrooted gene trees be drawn independently under the multispecies coalescent and observed without error. **ASTRAL\*** is the exact version of ASTRAL: it returns an unrooted species tree maximizing the total number of gene-tree quartets it displays. For $n = 4$ this is the quartet topology that agrees with the most gene trees. Here $\epsilon$ is an error probability, $f_0$ is a branch-length threshold and $d_\epsilon$ is a constant, both depending only on $\epsilon$.

**Theorem.** (Lower bound, four taxa) For $n = 4$ and unrooted internal branch length $f$: for every $\epsilon \in [0, 1/2)$ there are $f_0 > 0$ and $d_\epsilon$ such that for all $f \le f_0$ and $m \le d_\epsilon/f^2$, ASTRAL\* outputs the wrong quartet with probability at least $\epsilon$.

## Expansion

Under the multispecies coalescent the gene quartet matching the species quartet has probability $1 - \tfrac23 e^{-f}$ and each of the two alternatives $\tfrac13 e^{-f}$. The four-taxon lower bound is the anti-concentration of a binomial whose mean gap $\Theta(f)$ is smaller than its standard deviation $\Theta(m^{-1/2})$.

## Sources

- Shubhanshu Shekhar, Sebastien Roch, Siavash Mirarab, "Species Tree Estimation Using ASTRAL: How Many Genes Are Enough?", IEEE/ACM Transactions on Computational Biology and Bioinformatics 15 (2018), 1738–1747, <https://doi.org/10.1109/tcbb.2017.2757930>. Published version of arXiv:1704.06831, cited next; locators there refer to the arXiv version.
- Shubhanshu Shekhar, Sebastien Roch, Siavash Mirarab, "Species tree estimation using ASTRAL: how many genes are enough?", arXiv (2017). Theorem 2.2. <https://doi.org/10.48550/arXiv.1704.06831>
