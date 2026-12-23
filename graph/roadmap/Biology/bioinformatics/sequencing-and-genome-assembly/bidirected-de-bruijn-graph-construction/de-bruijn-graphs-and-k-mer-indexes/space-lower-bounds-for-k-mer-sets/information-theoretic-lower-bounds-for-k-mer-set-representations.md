# Information-theoretic lower bounds for k-mer set representations

**Setting.** Let $S$ be a set of $n$ distinct $k$-mers over an alphabet $\Sigma$ of size $\sigma$, so $S$ is an $n$-element subset of a universe of size $\sigma^k$. A *membership* data structure answers, for any $k$-mer $x$, whether $x \in S$, without errors. A *navigational* data structure answers, for $x \in S$, which of its $2\sigma$ possible one-character extensions belong to $S$ (the neighbours of $x$ in the node-centric de Bruijn graph of $S$).

**Membership lower bound** (Chikhi, Holub and Medvedev, Section 6, after Conway and Bromage). In the worst case over sets $S$ of size $n$, any membership data structure that stores every set in the same number of bits, or in a self-delimiting code, needs at least

$$L(n,k) = \log_2\binom{\sigma^k}{n}$$

bits, and

$$n\log_2\frac{\sigma^k}{n} \;\le\; L(n,k) \;\le\; n\log_2\frac{\sigma^k}{n} + n\log_2 e .$$

For a fixed alphabet size $\sigma \ge 2$ and a fixed $0 < \delta < 1$, in the range $1 \le n \le \sigma^{(1-\delta)k}$ the worst-case membership bound is $L(n,k) = \Theta(nk)$.

**Navigational and linear-set lower bounds** (Chikhi, Holub and Medvedev, Section 6). Let $\sigma = 4$, and write $\mathrm{CONST}(S)$ for the bit string that a data structure stores for a set $S$ of $k$-mers. For every navigational data structure and every $0 < \varepsilon < 1$ there are a $k$ and a nonempty set $S$ of $k$-mers with $|\mathrm{CONST}(S)| \ge |S|\,(3.24 - \varepsilon)$. Call $S$ *linear* if its node-centric de Bruijn graph is a single unitig, a unitig being a path through nodes $x_1, \dots, x_\ell$, $\ell \ge 1$, that is a single node or in which each $x_i$ with $1 < i < \ell$ has in-degree and out-degree $1$, $x_1$ has out-degree $1$ and $x_\ell$ has in-degree $1$ (Section 4.2). For every data structure that answers membership queries correctly on linear sets and every $0 < \varepsilon < 1$ there are $n \ge 1$, $k$ and a linear set $S$ of $n$ $k$-mers with $|\mathrm{CONST}(S)| \ge 2n(1 - \varepsilon)$.

## Remarks

The source's claims beyond the statement above. Chikhi, Holub and Medvedev report the two bounds of Chikhi et al. as counts (Section 6): with four letters, a navigational structure takes $L_{nav}(n,k) = 3.24\,n$ bits, and a linear set takes $L_{lin}(n,k) = 2n$ bits.

Chikhi et al. prove stronger forms over the alphabet $\{A, C, G, T\}$ (Section 3). The navigational bound holds with the constant $c = 8 - 3\log_2 3 \approx 3.245$ in place of $3.24$ (Section 5, Theorem 1); see [Navigational lower bound $(c - \varepsilon)\,n$](../../exists-le-length-of-is-navigational-stru.md) and [Navigational lower bound $3.24\,n$](../../exists-three-point-two-four-le-length.md). The bound of $2n(1 - \varepsilon)$ bits holds for every navigational data structure for their narrower class of linear sets, the sets of $k$-mers of a string whose $(k-1)$-mers are pairwise distinct, equivalently the sets whose de Bruijn graph is a simple path (Section 3; Section 6, Theorem 2, whose proof builds such sets with $n \ge 1$, Lemmas 6 and 7); see [Linear sets need $2n - 2$ bits](../../exists-two-mul-sub-two-le-length-of-is-l.md). They add that this bound for navigational data structures gives the same bound for membership data structures (Section 6).

Read as bounds for every $n$, the two counts fail for small sets, the first at $n = 1$ and the second at $(n, k) = (3, 2)$. This observation is the page's own, not the sources', and the statement above gives the weaker form that the theorems of Chikhi et al. support.

## Proof depends on

- [Partial binomial sums are at most $(eD/r)^r$](../../../../../../Combinatorics/binomial-coefficients/binomial-sums/bounds-on-partial-sums-of-binomial-coefficients/sum-choose-le-exp-mul-div-pow.md)

## Expansion

The membership bound is asymptotically met by a structure of Conway and Bromage. These bounds concern the worst case. The survey adds that the de Bruijn graphs met in practice tend to be well connected, and that static BOSS and Belazzougui's static structure use this to go below $L(n,k)$ on such data (Section 6).

## Sources

- R. Chikhi, J. Holub, P. Medvedev, "Data structures to represent a set of k-long DNA sequences", ACM Computing Surveys 54(1) (2022) (arXiv:1903.12312v4), Section 4.2 (unitigs) and Section 6 (space lower bounds, after Conway and Bromage 2011 and Chikhi et al. 2014), <https://doi.org/10.1145/3445967>, PMCID PMC12965495.
- R. Chikhi, A. Limasset, S. Jackman, J. T. Simpson and P. Medvedev, "On the representation of de Bruijn graphs", Journal of Computational Biology 22(5) (2015) 336–352, <https://doi.org/10.1089/cmb.2014.0160>; arXiv:1401.5383v4 (2014), Section 3 (the alphabet and linear sets), Section 4 (navigational data structures), Section 5 (Theorem 1) and Section 6 (Theorem 2), <https://arxiv.org/abs/1401.5383v4>. Locators are those of arXiv:1401.5383v4, which its arXiv listing describes as the journal version.
