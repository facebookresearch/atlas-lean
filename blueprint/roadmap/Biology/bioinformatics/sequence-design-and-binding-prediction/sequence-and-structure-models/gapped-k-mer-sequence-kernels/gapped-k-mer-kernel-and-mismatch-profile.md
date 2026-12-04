# Gapped k-mer kernel

Fix a finite alphabet $\mathcal{A}$ of size $b$ (for DNA $b = 4$), a word length $l$ and a number of informative positions $k$ with $1 \le k \le l$. A **gapped $k$-mer** is a pair $(P, w)$ where $P \subseteq \{1, \dots, l\}$ with $|P| = k$ is a set of informative positions and $w \in \mathcal{A}^P$ assigns a letter to each of them; the remaining $l - k$ positions are gaps (wildcards). For a sequence $S$ of length $|S| \ge l$, with $n = |S| - l + 1$ full $l$-mers $u_1, \dots, u_n$ (its length-$l$ windows), let $f_{(P,w)}(S)$ be the number of windows $u_i$ whose restriction to $P$ equals $w$, and let $f(S)$, indexed by the gapped $k$-mers, be the feature vector. The **gkm-kernel** of two such sequences is the normalized inner product

$$K(S_1, S_2) = \frac{\langle f(S_1), f(S_2) \rangle}{\sqrt{\langle f(S_1), f(S_1) \rangle \, \langle f(S_2), f(S_2) \rangle}}, \qquad \langle f(S_1), f(S_2) \rangle = \sum_{(P, w)} f_{(P,w)}(S_1)\, f_{(P,w)}(S_2),$$

the sum being over all gapped $k$-mers.

## Remarks

Ghandi, Lee, Mohammad-Noori and Beer state that $K(S, S)$ is equal to $1$ (Results, "Calculation of sequence similarity score using gapped k-mers", the sentence after Eq. (1)), which presupposes a full $l$-mer, that is, a sequence of at least $l$ letters; their count $n = \mathrm{length}(S) - l + 1$ of full $l$-mers (the clause after Eq. (2) that defines $n_1$ and $n_2$) is $0$ at length $l - 1$. They use the kernel in a support vector machine, gkm-SVM.

The source counts the gapped $k$-mers for DNA: $M$ "is the number of all gapped k-mers (i.e. for DNA sequences, $M = \binom{l}{k} 4^k$)" (Results, "Calculation of sequence similarity score using gapped k-mers", before Eq. (1)); the count is stated on [Mismatch-profile formula for the gapped k-mer kernel](mismatch-profile-formula-for-the-gapped-k-mer-kernel.md).

## Sources

- M. Ghandi, D. Lee, M. Mohammad-Noori and M. A. Beer, "Enhanced regulatory sequence prediction using gapped k-mer features", PLoS Computational Biology 10 (2014), e1003711, Results, "Calculation of sequence similarity score using gapped k-mers": the gapped $k$-mers, their count for DNA and the feature vector before Eq. (1), Eq. (1), the sentence after it, and the clause after Eq. (2) that counts the full $l$-mers, <https://doi.org/10.1371/journal.pcbi.1003711> (PMC4102394).
