# Information-theoretic lower bounds for k-mer set representations

**Setting.** Let $S$ be a set of $n$ distinct $k$-mers over an alphabet $\Sigma$ of size $\sigma$, so $S$ is an $n$-element subset of a universe of size $\sigma^k$. A *membership* data structure answers, for any $k$-mer $x$, whether $x \in S$, without errors. A *navigational* data structure answers, for $x \in S$, which of its $2\sigma$ possible one-character extensions belong to $S$ (the neighbours of $x$ in the node-centric de Bruijn graph of $S$).

**Membership lower bound.** In the worst case over sets $S$ of size $n$, any membership data structure needs at least

$$L(n,k) = \log_2\binom{\sigma^k}{n}$$

bits, and

$$n\log_2\frac{\sigma^k}{n} \;\le\; L(n,k) \;\le\; n\log_2\frac{\sigma^k}{n} + n\log_2 e .$$

Since $0 \le \log_2(\sigma^k/n) \le k\log_2\sigma$, a set that is exponentially sparse in $k$ needs $L(n,k) = \Theta(nk)$ bits.

**Navigational lower bounds** (Chikhi et al., Theorems 1 and 2). Let $\sigma = 4$, and write $\mathrm{CONST}$ for the constructor of a navigational data structure, which maps each set of $k$-mers to a bit string. For every navigational data structure and every $0 < \varepsilon < 1$ there are a $k$ and a nonempty set $x$ of $k$-mers with $|\mathrm{CONST}(x)| \ge |x|\,(c - \varepsilon)$, where $c = 8 - 3\log_2 3 \approx 3.25$. Call $S$ *linear* if it is the set of $k$-mers of a string whose $(k-1)$-mers are pairwise distinct, equivalently if its node-centric de Bruijn graph is a simple path. For every navigational data structure for linear sets (one whose answers are required to be correct on linear sets only) and every $0 < \varepsilon < 1$ there are $n \ge 1$, $k$ and a linear set $S$ of $n$ $k$-mers with $|\mathrm{CONST}(S)| \ge 2n(1 - \varepsilon)$.

## Remarks

The membership bound is the survey's worst-case bound: "How many bits are necessary to store $S$, in the worst case, so membership queries can be answered (without mistakes)?" (Section 6). Its bits are read as those of a fixed-size memory or of a self-delimiting code.

Of the navigational bounds of Chikhi et al., the survey says: "They showed that $L_{nav}(n,k)=3.24\,n$ bits are required to represent a navigational data structure (for $\sigma=4$)" (Section 6); this fails, see the Expansion. Its linear sets are broader than the statement's, which are Chikhi et al.'s (Section 3): "They call $S$ linear if the node-centric de Bruijn graph of $S$ is a single unitig" (Section 6), which also admits cycles; and it says: "They showed that the number of bits needed to represent $S$ that is linear is $L_{lin}(n,k)=2n$" (Section 6); this fails, see the Expansion.

Chikhi et al.'s theorems, as printed, allow the empty set: Theorem 1 gives "a $k$ and $x \subseteq \Sigma^k$ such that $|\mathrm{CONST}(x)| \ge |x| \cdot (c - \epsilon)$" (Section 5), and Theorem 2 "$(n,k)$ and a set of $k$-mers $S$ of cardinality $n$, such that $|\mathrm{CONST}(S)| \ge 2n(1 - \epsilon)$" (Section 6), which $x = \emptyset$ and $n = 0$ satisfy. Their proofs construct nonempty sets, as the statement requires.

## Proof depends on

- [Partial binomial sums are at most $(eD/r)^r$](../../../../../../Combinatorics/binomial-coefficients/binomial-sums/bounds-on-partial-sums-of-binomial-coefficients/sum-choose-le-exp-mul-div-pow.md)

## Expansion

There are $\binom{\sigma^k}{n}$ possible sets, and a structure that answers membership correctly must distinguish all of them, which gives $L(n,k)$; the two-sided estimate follows from $(N/n)^n \le \binom{N}{n} \le (eN/n)^n$. The membership bound is asymptotically met by a structure of Conway and Bromage. A navigational structure escapes it because it is only queried on $k$-mers known to be in $S$, so it need not separate sets that agree on all neighbourhoods. These are worst-case bounds; de Bruijn graphs of real genomes are highly connected, and practical navigational structures (BOSS, spectrum-preserving string sets) use fewer bits per $k$-mer than the worst-case bounds on such inputs.

Derived here, not stated in the source: the survey's two navigational bounds fail for small sets. For $\sigma = 4$ and $n = 1$, the one-character extensions of a $k$-mer $x$ that lie in $\{x\}$ are $\{x\}$ if $x$ is a constant string $a^k$ and none otherwise, a function of $x$ alone. So the structure whose constructor outputs the empty bit string, and whose query returns $\{x\}$ for a constant $x$ and $\emptyset$ otherwise, answers every navigational query on every set of one $k$-mer, linear or not, with $0$ bits, fewer than $3.24\,n$ and $2n$. For $(n,k) = (3,2)$ there are only $24$ linear sets, one for each string of four distinct letters, and $32$ sets whose de Bruijn graph is a single unitig, with the $8$ three-cycles $\{ab, bc, ca\}$; so a membership structure for either class that stores the index of its set among them uses $5 \lt 2n = 6$ bits, and it answers navigational queries too.

## Sources

- R. Chikhi, J. Holub, P. Medvedev, "Data structures to represent a set of k-long DNA sequences", ACM Computing Surveys 54(1) (2022), Section 6 (space lower bounds, after Conway and Bromage 2011 and Chikhi et al. 2014), <https://doi.org/10.1145/3445967>, PMCID PMC12965495.
- R. Chikhi, A. Limasset, S. Jackman, J. T. Simpson and P. Medvedev, "On the representation of de Bruijn graphs", Journal of Computational Biology (2015), <https://doi.org/10.1089/cmb.2014.0160>; arXiv:1401.5383 (v4, 2014), Section 3 (linear sets), Section 5 (Theorem 1) and Section 6 (Theorem 2), <https://doi.org/10.48550/arXiv.1401.5383>.
