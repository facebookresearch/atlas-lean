# Proof of the block model threshold conjecture

Above the Kesten–Stigum threshold $(a-b)^2>2(a+b)$, polynomial-time algorithms recover partitions of the sparse two-community block model positively correlated with the truth.

**Theorem (Massoulié; Mossel–Neeman–Sly).** Let $G\sim\mathcal G(n,a/n,b/n)$ be the sparse two-community stochastic block model with i.i.d. uniform labels $\sigma\in\{+1,-1\}^V$ and constants $a,b>0$. If

$$
(a-b)^2>2(a+b),
$$

then there is a polynomial-time algorithm that outputs a labeling $\hat\sigma\in\{+1,-1\}^V$ such that, for some $\delta>0$ depending on $a,b$,

$$
\mathbb P\Big(\frac1n\Big|\sum_v\hat\sigma_v\sigma_v\Big|\ge\delta\Big)\to1.
$$

Together with the impossibility below the threshold, this establishes $(a-b)^2=2(a+b)$ as the threshold for weak recovery. The condition is symmetric in $a$ and $b$, so it covers disassortative models ($b>a$) as well. Massoulié's algorithm uses the spectrum of a matrix counting self-avoiding paths of length about $\log n$; Mossel–Neeman–Sly use counts of non-backtracking walks.

## Expansion

Define the path-expansion (or non-backtracking walk) matrix and compute the expectation and variance of its quadratic forms against the label vector. For paths of length $\ell$ the informative eigenvalue has the scale $((a-b)/2)^\ell$, where $a-b$ may be negative; the relevant comparison is of the magnitude $|a-b|/2$ per step with the square root $\sqrt{(a+b)/2}$ of the growth rate per step, and the source's algorithm selects the eigenvector whose eigenvalue has the largest magnitude below the Perron eigenvalue. A weak Ramanujan property bounds the remaining spectrum. Round the selected eigenvector to signs and check correlation.

## Depends on

- [Block-model graph law as a probability mass function](../../../../GraphTheory/random-graphs/random-graphs-exponential-families-and-block-mod/sbm-graph-pmf.md)
- [The Kesten–Stigum theorem](../../../../Probability/branching-processes/galton-watson-process/kesten-stigum-l-log-l-criterion.md)
- [Impossibility of weak recovery below the Kesten-Stigum threshold](weak-recovery-impossibility-below-kesten-stigum.md)

## Proof depends on

- [Block-model graph law as a probability mass function](../../../../GraphTheory/random-graphs/random-graphs-exponential-families-and-block-mod/sbm-graph-pmf.md)
- [The Kesten–Stigum theorem](../../../../Probability/branching-processes/galton-watson-process/kesten-stigum-l-log-l-criterion.md)
- [Impossibility of weak recovery below the Kesten-Stigum threshold](weak-recovery-impossibility-below-kesten-stigum.md)

## Sources

- E. Mossel, J. Neeman and A. Sly, *A proof of the block model threshold conjecture*, Combinatorica 38(3) (2018), main theorem. <https://doi.org/10.1007/s00493-016-3238-8>
- L. Massoulié, *Community detection thresholds and the weak Ramanujan property*, Proceedings of the 46th Annual ACM Symposium on Theory of Computing (2014), main theorem. <https://doi.org/10.1145/2591796.2591857>
