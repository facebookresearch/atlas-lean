# Expected candidates at fixed genus are quadratic

This page asks how many intervals are, on average, candidates of the interval-splitting rule when RNA structures of a fixed topological genus are folded by sparsified dynamic programming. It works under an assumption about how often optimal sub-structures are irreducible.

**Setting.** In dynamic-programming folding, the optimal score $W_{i,j}$ of the interval $[i,j]$ is computed by the splitting rule $\Lambda^*$, $W_{i,j} = \max_k\{L_{i,k} + L_{k+1,j}\}$, which costs $O(n^3)$ overall. Here $L_v$ is the optimal solution (score) over $v$. An interval $v$ with optimal solution $L_v$ is a **$\Lambda$-candidate** if $L_v > L_{v_1} + L_{v_2}$ for every proper split $v = v_1 \dot\cup v_2$ produced by $\Lambda$. If the splitting rule is **$s$-compatible** with the enclosing rule, every optimal solution is obtained from candidates only, so the recursion may range over candidates, $W_{i,j} = \max_{[i,k]\ \text{candidate}}\{L_{i,k} + L_{k+1,j}\}$, in time $O(nZ)$ with $Z$ the number of candidates. Under the **polymer-zeta property** (the probability of an unsplittable structure over an interval of length $m$ is $b\,m^{-c}$ with $c > 1$) one gets $\mathbb{E}[Z] = O(n)$ and an $O(n^2)$ algorithm.

Let $\mathbf{d}_g(n)$ count genus-$g$ RNA structures (diagrams over one backbone with $n$ vertices, in which each vertex lies in at most one arc and every arc $(i,j)$ has length $j - i \ge 2$, whose fatgraph has topological genus $g$) and $\mathbf{d}^*_g(n)$ the irreducible ones (those that cannot be cut between two vertices without cutting an arc). Let $\Omega(n) = \sum_{m=1}^n(n - m + 1)$ be the number of intervals of a sequence of length $n$.

An mfe (minimum free energy, that is, optimal) structure over an interval is a structure realizing the optimal score of that interval. Let $\mathbb{E}_g(n)$ be the expected number of $\Lambda^*$-candidates among the $\Omega(n)$ intervals of a sequence of length $n$ when genus-$g$ structures are folded.

**Theorem.** If an mfe genus-$g$ structure over an interval of length $m$ is irreducible with probability $\mathbf{d}^*_g(m)/\mathbf{d}_g(m)$, then the expected number of candidates for sequences of length $n$ satisfies

$$\mathbb{E}_g(n) = \Theta(n^2), \qquad \frac{\mathbb{E}_g(n)}{\Omega(n)} \sim \frac{\mathbf{d}^*_g(n)}{\mathbf{d}_g(n)} \sim b_g > 0 ,$$

where $b_g$ is a constant.

So, unlike the polymer-zeta prediction, the candidate set has quadratic expected size: sparsification of $\Lambda^*$ reduces running time only by a constant factor rather than by a factor of $n$.

## Expansion

Since $\mathbf{D}_g$ and $\mathbf{D}^*_g$ have the same dominant singularity and singular exponent, the ratio $\mathbf{d}^*_g(m)/\mathbf{d}_g(m)$ tends to a positive constant rather than decaying like $m^{-c}$. The expected candidate count is $\sum_{m=1}^n (n - m + 1)\,\mathbb{P}_g(m)$, where $\mathbb{P}_g(m) = \mathbf{d}^*_g(m)/\mathbf{d}_g(m)$. Splitting the sum at a fixed $m_0$ and using the limit of $\mathbb{P}_g(m)$ shows that the count is asymptotic to $b_g\,\Omega(n)$.

## Sources

- Fenix WD Huang, Christian M Reidys, "On the combinatorics of sparsification", Algorithms for Molecular Biology 7 (2012), 28, <https://doi.org/10.1186/1748-7188-7-28>. Published version of arXiv:1201.0308, cited next; locators there refer to the arXiv version.
- Fenix W. D. Huang, Christian M. Reidys, "On the combinatorics of sparsification", arXiv (2011). Theorem 3. <https://doi.org/10.48550/arXiv.1201.0308>
