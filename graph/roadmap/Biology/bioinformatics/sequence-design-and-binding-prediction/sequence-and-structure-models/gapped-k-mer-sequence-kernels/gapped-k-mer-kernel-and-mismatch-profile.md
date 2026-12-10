# Gapped k-mer kernel

Fix a finite alphabet $\mathcal{A}$ of size $b$ (for DNA $b = 4$), a word length $l$ and a number $k$ of informative positions. A **gapped $k$-mer** is a pair $(P, w)$ where $P \subseteq \{1, \dots, l\}$ with $|P| = k$ is a set of informative positions and $w \in \mathcal{A}^P$ assigns a letter to each of them; the positions outside $P$ are gaps (wildcards). The windows $u_1, \dots, u_n$ of a sequence $S$ are its full $l$-mers in order of position, $n = |S| - l + 1$ of them when $|S| \ge l$ and none when $|S| < l$. Let $f_{(P,w)}(S)$ be the number of windows $u_i$ whose restriction to $P$ equals $w$, and let $f(S)$, indexed by the gapped $k$-mers, be the feature vector. The **gkm-kernel** of two sequences is the normalized inner product

$$K(S_1, S_2) = \frac{\langle f(S_1), f(S_2) \rangle}{\sqrt{\langle f(S_1), f(S_1) \rangle \, \langle f(S_2), f(S_2) \rangle}}, \qquad \langle f(S_1), f(S_2) \rangle = \sum_{(P, w)} f_{(P,w)}(S_1)\, f_{(P,w)}(S_2),$$

the sum being over all gapped $k$-mers, with the convention $x / 0 = 0$.

## Remarks

**The source's version.** Ghandi, Lee, Mohammad-Noori and Beer define the kernel for $1 \le k \le l$ and sequences of at least $l$ letters (Results, "Calculation of sequence similarity score using gapped k-mers", before Eq. (1), Eq. (1) and the clause after Eq. (2)). Their gapped $k$-mers are "characterized by two parameters; (1) $l$, the whole word length including gaps, and (2) $k$, the number of informative, or non-gapped, positions in each word. The number of gaps is thus $l - k$." For a sequence $S$ of length $|S| \ge l$, with $n = |S| - l + 1$ full $l$-mers, the feature vector is $f(S) = (f_1, \dots, f_M)$, "where $M$ is the number of all gapped $k$-mers …, and $f_i$'s are the counts of the corresponding gapped $k$-mers appeared in the sequence $S$", and the gkm-kernel is "the normalized inner product of the corresponding feature vectors", $K(S_1, S_2) = \langle f(S_1), f(S_2) \rangle / \sqrt{\langle f(S_1), f(S_1) \rangle \, \langle f(S_2), f(S_2) \rangle}$ with $\langle f(S_1), f(S_2) \rangle = \sum_{i=1}^{M} f_i(S_1) f_i(S_2)$ (Eq. (1)).

Ghandi, Lee, Mohammad-Noori and Beer state that $K(S, S)$ is equal to $1$ (Results, "Calculation of sequence similarity score using gapped k-mers", the sentence after Eq. (1)), which presupposes a full $l$-mer, that is, a sequence of at least $l$ letters; their count $n = \mathrm{length}(S) - l + 1$ of full $l$-mers (the clause after Eq. (2) that defines $n_1$ and $n_2$) is $0$ at length $l - 1$. They use the kernel in a support vector machine, gkm-SVM.

The source counts the gapped $k$-mers for DNA: $M$ "is the number of all gapped k-mers (i.e. for DNA sequences, $M = \binom{l}{k} 4^k$)" (Results, "Calculation of sequence similarity score using gapped k-mers", before Eq. (1)); the count is stated on [Mismatch-profile formula for the gapped k-mer kernel](mismatch-profile-formula-for-the-gapped-k-mer-kernel.md).

## Sources

- M. Ghandi, D. Lee, M. Mohammad-Noori and M. A. Beer, "Enhanced regulatory sequence prediction using gapped k-mer features", PLoS Computational Biology 10 (2014), e1003711, Results, "Calculation of sequence similarity score using gapped k-mers": the gapped $k$-mers and their parameters, their count for DNA and the feature vector before Eq. (1), Eq. (1), the sentence after it, and the clause after Eq. (2) that counts the full $l$-mers, <https://doi.org/10.1371/journal.pcbi.1003711> (PMC4102394).
