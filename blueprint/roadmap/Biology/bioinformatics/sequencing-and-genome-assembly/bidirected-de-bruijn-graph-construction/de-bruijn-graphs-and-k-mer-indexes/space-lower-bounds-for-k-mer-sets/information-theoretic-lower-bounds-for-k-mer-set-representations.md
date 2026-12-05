# Information-theoretic lower bounds for k-mer set representations

**Setting.** Let $S$ be a set of $n$ distinct $k$-mers over an alphabet $\Sigma$ of size $\sigma$, so $S$ is an $n$-element subset of a universe of size $\sigma^k$. A *membership* data structure answers, for any $k$-mer $x$, whether $x \in S$, without errors. A *navigational* data structure answers, for $x \in S$, which of its $2\sigma$ possible one-character extensions belong to $S$ (the neighbours of $x$ in the node-centric de Bruijn graph of $S$).

**Membership lower bound** (Chikhi, Holub and Medvedev, Section 6, after Conway and Bromage). In the worst case over sets $S$ of size $n$, any membership data structure needs at least

$$L(n,k) = \log_2\binom{\sigma^k}{n}$$

bits, and

$$n\log_2\frac{\sigma^k}{n} \;\le\; L(n,k) \;\le\; n\log_2\frac{\sigma^k}{n} + n\log_2 e .$$

Since $0 \le \log_2(\sigma^k/n) \le k\log_2\sigma$, a set that is exponentially sparse in $k$ needs $L(n,k) = \Theta(nk)$ bits.

**Navigational and linear-set lower bounds** (Chikhi, Holub and Medvedev, Section 6). Let $\sigma = 4$, and write $\mathrm{CONST}(S)$ for the bit string that a data structure stores for a set $S$ of $k$-mers. For every navigational data structure and every $0 < \varepsilon < 1$ there are a $k$ and a nonempty set $x$ of $k$-mers with $|\mathrm{CONST}(x)| \ge |x|\,(3.24 - \varepsilon)$. Call $S$ *linear* if its node-centric de Bruijn graph is a single unitig, where a unitig "is a path over the nodes $x_1,\dots,x_\ell$, with $\ell \ge 1$ such that either (1) $\ell = 1$, or (2) for all $1 < i < \ell$, the out- and in-degree of $x_i$ is 1 and the in-degree of $x_\ell$ is 1 and the out-degree of $x_1$ is 1" (Section 4.2). For every data structure that answers membership queries correctly on linear sets and every $0 < \varepsilon < 1$ there are $n \ge 1$, $k$ and a linear set $S$ of $n$ $k$-mers with $|\mathrm{CONST}(S)| \ge 2n(1 - \varepsilon)$.

## Remarks

The membership bound is the survey's worst-case bound: "How many bits are necessary to store $S$, in the worst case, so membership queries can be answered (without mistakes)?" (Section 6). Its bits are read as those of a fixed-size memory or of a self-delimiting code.

The survey states its bounds as "They showed that $L_{nav}(n,k)=3.24\,n$ bits are required to represent a navigational data structure (for $\sigma=4$)" and, after "They call $S$ linear if the node-centric de Bruijn graph of $S$ is a single unitig", "They showed that the number of bits needed to represent $S$ that is linear is $L_{lin}(n,k)=2n$" (Section 6); read for every $n$, the first fails at $n = 1$ and the second at $(n, k) = (3, 2)$, see the Expansion.

In arXiv:1401.5383v4, Chikhi et al. state stronger forms, over $\Sigma = \{A, C, G, T\}$ (Section 3). Theorem 1: "Consider an arbitrary NDS and let CONST be its constructor. For any $0 < \epsilon < 1$, there exists a $k$ and $x \subseteq \Sigma^k$ such that $|\mathrm{CONST}(x)| \ge |x| \cdot (c - \epsilon)$, where $c = 8 - 3 \lg 3 \approx 3.25$" (Section 5). Theorem 2: "Consider an arbitrary NDS for linear de Bruijn graphs and let CONST be its constructor. Then, for any $0 < \epsilon < 1$, there exists $(n,k)$ and a set of $k$-mers $S$ of cardinality $n$, such that $|\mathrm{CONST}(S)| \ge 2n(1 - \epsilon)$" (Section 6), and "Theorem 2's lower bound of $2n$ bits on a NDS immediately implies the same bound for membership data structures" (Section 6), where "We define $S$ to be a linear dBG if there exists a string $x$ where all the $(k-1)$-mers of $x$ are distinct and $S$ is the set of $k$-mers present in $x$. Equivalently, $S$ is a linear dBG if and only if the graph is a simple path" (Section 3).

Both theorems, as printed, allow the empty set, which $x = \emptyset$ and $n = 0$ satisfy, and Theorem 2 does not say that its $S$ is linear. Their proofs construct nonempty sets, and for Theorem 2 the sets of $k$-mers of strings "not containing any repeated $(k-1)$-mer", which "correspond to two different linear de Bruijn graphs" (Section 6, Lemma 7), as the statement requires.

## Proof depends on

- [Partial binomial sums are at most $(eD/r)^r$](../../../../../../Combinatorics/binomial-coefficients/binomial-sums/bounds-on-partial-sums-of-binomial-coefficients/sum-choose-le-exp-mul-div-pow.md)

## Expansion

There are $\binom{\sigma^k}{n}$ possible sets, and a structure that answers membership correctly must distinguish all of them, which gives $L(n,k)$; the two-sided estimate follows from $(N/n)^n \le \binom{N}{n} \le (eN/n)^n$. The membership bound is asymptotically met by a structure of Conway and Bromage. A navigational structure escapes it because it is only queried on $k$-mers known to be in $S$, so it need not separate sets that agree on all neighbourhoods. These are worst-case bounds; the survey notes that de Bruijn graphs arising in practice are typically highly connected, and that the static BOSS and the static Belazzougui data structures beat the navigational bound in practice by taking advantage of this (Section 6).

Derived here, not stated in the source: the survey's two bounds fail for small sets. For $\sigma = 4$ and $n = 1$, the one-character extensions of a $k$-mer $x$ that lie in $\{x\}$ are $\{x\}$ if $x$ is a constant string $a^k$ and none otherwise, a function of $x$ alone. So the structure whose constructor outputs the empty bit string, and whose query returns $\{x\}$ for a constant $x$ and $\emptyset$ otherwise, answers every navigational query on every set of one $k$-mer, with $0$ bits, fewer than $3.24\,n$. For $(n,k) = (3,2)$ there are only $32$ linear sets: the $24$ whose de Bruijn graph is a simple path, one for each string of four distinct letters, and the $8$ three-cycles $\{ab, bc, ca\}$; so a membership structure for either class that stores the index of its set among them uses $5 \lt 2n = 6$ bits, and it answers navigational queries too.

Derived here, not stated in the source: the statement follows from the forms of Chikhi et al. Since $c = 8 - 3\log_2 3 \approx 3.245 > 3.24$, their Theorem 1 gives $|\mathrm{CONST}(x)| \ge |x|\,(c - \varepsilon) \ge |x|\,(3.24 - \varepsilon)$. A data structure that answers membership queries correctly on linear sets answers their navigational queries too, so it is a navigational data structure for linear sets; it answers correctly on every set whose de Bruijn graph is a simple path, since such a graph is a single unitig, so it is a navigational data structure for linear de Bruijn graphs in their sense; and the set $S$ the proof of their Theorem 2 constructs, whose graph is a simple path, is a single unitig, so it is linear in the statement's sense.

## Sources

- R. Chikhi, J. Holub, P. Medvedev, "Data structures to represent a set of k-long DNA sequences", ACM Computing Surveys 54(1) (2022), Section 4.2 (unitigs) and Section 6 (space lower bounds, after Conway and Bromage 2011 and Chikhi et al. 2014), <https://doi.org/10.1145/3445967>, PMCID PMC12965495.
- R. Chikhi, A. Limasset, S. Jackman, J. T. Simpson and P. Medvedev, "On the representation of de Bruijn graphs", Journal of Computational Biology 22(5) (2015) 336–352, <https://doi.org/10.1089/cmb.2014.0160>; arXiv:1401.5383 (v4, 2014), Section 3 (the alphabet and linear sets), Section 4 (navigational data structures), Section 5 (Theorem 1) and Section 6 (Theorem 2), <https://doi.org/10.48550/arXiv.1401.5383>. Locators and quotations are those of arXiv:1401.5383v4.
