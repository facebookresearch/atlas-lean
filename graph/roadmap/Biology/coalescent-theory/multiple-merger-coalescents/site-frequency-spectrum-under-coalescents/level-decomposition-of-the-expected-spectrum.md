# Level decomposition of the expected site-frequency spectrum under Λ-coalescents

Let $\Lambda \ne 0$ be a finite measure on $[0, 1]$ and $n \ge 2$. Let $(Y_t)$ be the block-counting process of the $\Lambda$-coalescent started from $n$ singletons, with jump rates $q_{ij} = \binom{i}{i-j+1}\lambda_{i,i-j+1}$ for $i > j \ge 1$ and embedded jump probabilities $p_{ij} = q_{ij}/(-q_{ii})$; let $g(n, m) = E_n\int_0^\infty \mathbf 1(Y_s = m)\,ds$ be the expected time it spends with $m$ blocks, so that $g(m, m) = 1/(-q_{mm})$ and $g(n, m) = \sum_{k=m}^{n-1} p_{nk}\,g(k, m)$ for $n > m \ge 2$; call $k$ a visited level if $g(n, k) > 0$, equivalently if $Y$ takes the value $k$ with positive probability (levels can be skipped: for $n = 3$ and $\Lambda = \delta_1$ it jumps from $3$ blocks to $1$, and level $2$ is never visited); and for each visited level $k$ let $p^{(n)}[k, i]$ be the probability that, given that there are at some time exactly $k$ branches, a given one of them subtends exactly $i$ of the $n$ leaves. This conditional probability is undefined at a level that is not visited, and such a level contributes nothing below. Then for $1 \le i \le n - 1$ the [expected length](expected-length.md) of branches subtending $i$ copies satisfies

$$E[L_i] = \sum_{\substack{2 \le k \le n-i+1 \\ g(n, k) > 0}} p^{(n)}[k, i]\cdot k\cdot g(n, k),$$

and hence the [expected site frequency spectrum](expected-sfs.md) is $E[\xi_i] = \frac\theta2\sum_{2 \le k \le n-i+1,\ g(n, k) > 0} p^{(n)}[k, i]\cdot k\cdot g(n, k)$ (Birkner, Blath and Eldon 2013, Proposition 1.1 and eqs. (6)–(8)). The target is this level decomposition, with the recursion for $p^{(n)}[k, i]$ given in the source's appendix run only over visited levels, as an identity with the first-step definition of the expected length.

## Depends on

- [Generator of the Λ-coalescent block-counting process](../../coalescents/block-counting-generator.md)
- [Embedded jump probabilities of the Λ-coalescent block-counting process](embedded-block-counting-jump-probabilities.md)
- [Green function of the Λ-coalescent block-counting process](block-counting-green-function.md)
- [First-jump recursion for the block-counting Green function](block-counting-green-function-recursion.md)
- [Conditional branch-size probabilities at a coalescent level](conditional-branch-size-probabilities.md)
- [Boundary conditions for conditional branch-size probabilities](conditional-branch-size-boundaries.md)
- [Appendix recursion for conditional branch-size probabilities](conditional-branch-size-recursion.md)
- [Expected length of branches subtending i sample copies](expected-length.md)
- [Expected site frequency spectrum under a Λ-coalescent](expected-sfs.md)
- [The expected branch length is the whole occupation sum](expected-length-eq-sum.md)
- [First-step decomposition of the expected branch lengths](expected-length-eq.md)

## Proof depends on

- The Appendix proof of the expected-spectrum proposition, identified by the source as a decomposition according to the level where a mutation arises.
- The Appendix proposition giving the recursion for $p^{(n)}[k,b]$.

## Expansion

1. Give a source-stated treatment of visited levels: relate $g(n,k)>0$ to positive probability that the block-counting process reaches $k$, and address conditional probabilities at levels reached with probability zero. Levels that are skipped must not leave undefined terms in the spectrum sum.
2. State and justify the branch-size recursion over visited levels, including all conditioning denominators and zero-probability intermediate levels.
3. Establish the displayed level decomposition of $\mathbb E[L_i]$ over visited levels.
4. Identify that decomposition with the [block-size jump-chain occupation sum](expected-length-eq-sum.md) and the [first-step definition of expected length](expected-length-eq.md).
5. Put every step of the expected-spectrum proposition's Appendix proof on dependency pages, including the mutation contribution at each level.
6. State the variance and covariance recursions and the $\Xi$-coalescent analogues as separate results with settled sources and their own proof dependencies.

## Sources

- M. Birkner, J. Blath and B. Eldon, Statistical properties of the site-frequency spectrum associated with Λ-coalescents, Genetics 195 (2013), 1037–1053. <https://doi.org/10.1534/genetics.113.156612>
