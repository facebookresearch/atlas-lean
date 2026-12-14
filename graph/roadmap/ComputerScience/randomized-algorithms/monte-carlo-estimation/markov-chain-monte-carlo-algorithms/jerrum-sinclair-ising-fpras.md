# Jerrum–Sinclair FPRAS for the ferromagnetic Ising model

Jerrum and Sinclair give a fully polynomial randomized approximation scheme for the partition function of any ferromagnetic Ising system, by simulating a rapidly mixing Markov chain on subgraph configurations instead of spin configurations.

**Theorem (Jerrum and Sinclair, 1993).** Let $G = (V, E)$ be a finite simple graph with $n = |V| \ge 2$ sites, given by adjacency lists, let $J \colon E \to \mathbb{R}_{\ge 0}$ be ferromagnetic interaction energies, $B \in \mathbb{R}$ a uniform external field and $\beta \ge 0$ an inverse temperature. The Ising partition function is

$$
Z = \sum_{\sigma \in \{-1, +1\}^V} \exp\Big( \beta \sum_{\{i,j\} \in E} J_{ij}\, \sigma_i \sigma_j + \beta B \sum_{k \in V} \sigma_k \Big).
$$

Work in the real-number model of the source: arithmetic operations, comparisons, and evaluations of $\exp$, $\cosh$ and $\tanh$ on real numbers cost one step each, and the algorithm may flip a coin with any computed real probability in one step. There is a randomized algorithm that, given $G$, $J$, $B$, $\beta$ and $\varepsilon \in (0, 1)$, outputs a real number $Y$ with $\Pr[(1 - \varepsilon) Z \le Y \le (1 + \varepsilon) Z] \ge 3/4$, using a number of steps bounded by a polynomial in $n$ and $\varepsilon^{-1}$, uniformly in $J$, $B$ and $\beta$. No claim is made about bit complexity: for instance, with one edge, $J = 2^{b}$, $\beta = 1$ and $B = 0$, a binary constant-factor approximation of $Z$ already needs about $2^{b}$ bits.

## Expansion

*Positive support.* An edge with $\beta J_e = 0$ contributes the factor $1$ to every term of $Z$, so all such edges are deleted; if no edge remains, $Z = (2\cosh(\beta B))^{n}$ is computed exactly. Otherwise every remaining edge has $\lambda_e = \tanh(\beta J_e) \in (0, 1)$. The high-temperature expansion gives $Z = 2^{n} \cosh(\beta B)^{n} \prod_{e} \cosh(\beta J_e) \cdot Z'(\mu)$ with

$$
Z'(\mu) = \sum_{X \subseteq E} \mu^{|\mathrm{odd}(X)|} \prod_{e \in X} \lambda_e, \qquad \mu = \tanh(\beta |B|) \in [0, 1),
$$

where $\mathrm{odd}(X)$ is the set of vertices of odd degree in $(V, X)$. For $\mu > 0$ every subgraph has positive weight $w(X) = \mu^{|\mathrm{odd}(X)|} \prod_{e \in X} \lambda_e$, and the *subgraphs chain* of the source (§4), on the $2^{m}$ subsets of the $m$ remaining edges, makes one step from $X$ as follows: with probability $1/2$ it stays at $X$; otherwise it picks a uniformly random remaining edge $e$, sets $Y = X \triangle \{e\}$, and moves to $Y$ with probability $\min\{1, w(Y)/w(X)\}$, staying at $X$ otherwise. Every state has self-loop probability at least $1/2$, so the chain is aperiodic and all eigenvalues of its transition matrix are nonnegative; it is reversible with respect to $\pi(X) = w(X)/Z'(\mu)$. (Without the $1/2$ holding step the chain can have an eigenvalue close to $-1$: for one edge with $a = \lambda\mu^{2}$ the always-proposing chain has transition matrix $\begin{pmatrix} 1 - a & a \\ 1 & 0 \end{pmatrix}$ with eigenvalue $-a$, which tends to $-1$ as $\lambda, \mu \to 1$; with the holding step the nontrivial eigenvalue is $(1 - a)/2 \ge 0$.) The source's canonical paths, which unwind the symmetric difference of two subgraphs, have congestion at most $2m\mu^{-4}$, so the conductance is at least $\mu^{4}/(4m)$ (its Theorem 7). The chain is started at the empty subgraph, which has the largest weight $w(\emptyset) = 1 \ge w(X)$ because $\lambda_e, \mu \le 1$, so $\pi(\emptyset) \ge 2^{-m}$; by the lazy-chain mixing bound (its Theorem 6), $16 m^{2} \mu^{-8}(\ln \delta^{-1} + m)$ steps bring the distribution within total variation distance $\delta$ of $\pi$. For $\mu \ge 1/n$ this is at most $16 m^{2} n^{8}(\ln \delta^{-1} + m)$ steps.

*Field schedule.* At $\mu = 1$ every subgraph has weight $\prod_{e \in X} \lambda_e$, so $Z'(1) = \prod_{e} (1 + \lambda_e)$ is computed exactly. Let $\mu = \tanh(\beta |B|) \in [0, 1)$ be the target, $K = \lceil n(1 - \mu) \rceil$, so $1 \le K \le n$, and set $\mu_k = 1 - k/n$ for $0 \le k < K$ and $\mu_K = \mu$. Consecutive values satisfy $0 \le \mu_{k+1} < \mu_k \le \mu_{k+1} + 1/n$, and every value at which the chain is run satisfies $\mu_k \ge \mu_{K-1} \ge 1/n$. For each $k < K$,

$$
\frac{Z'(\mu_{k+1})}{Z'(\mu_k)} = \mathbb{E}_{\pi_{\mu_k}}\Big[\Big(\frac{\mu_{k+1}}{\mu_k}\Big)^{|\mathrm{odd}(X)|}\Big],
$$

the mean of a random variable with values in $[0, 1]$ (the indicator that $X$ is even when $\mu_{k+1} = 0$), and the source's Lemma 4 shows that this ratio is at least $1/10$ whenever $\mu_{k+1} < \mu_k \le \mu_{k+1} + 1/n$. Hence each of the at most $n$ ratios is estimated within a factor $1 \pm \varepsilon/(2n)$ with failure probability at most $1/(4n)$ from $O(n^{2}\varepsilon^{-2}\log n)$ samples of the chain at $\mu_k$ (each sample drawn at total-variation tolerance $\delta = O(\varepsilon/n)$ so the expectation bias is $O(\varepsilon/n)$, with the $n^{2}/\varepsilon^{2}$ factor from relative accuracy $\varepsilon/(2n)$ and the $\log n$ factor from confidence boosting to $1 - 1/(4n)$); by a union bound over the at most $n$ ratios, the product $Z'(1) \prod_{k < K} (\text{estimate}_k)$ estimates $Z'(\mu)$ within a factor $1 \pm \varepsilon$ with probability at least $3/4$ (the source's Lemma 3 and Theorem 5). The case $B = 0$ is the last step $\mu_K = 0$ and needs no separate treatment. As an independent check of the last ratio when $\mu < 1/n$: comparing the two Ising sums term by term gives $Z'(1/n)/Z'(0) \le e^{4/3}$, since $\operatorname{artanh}(1/n) \le 4/(3n)$ for $n \ge 2$.

Key unstated prerequisites needed before this node is ready for formalization:

- The high-temperature (subgraph) expansion of the ferromagnetic Ising partition function on the positive support, with weights $\tanh(\beta J_e)$ and $\tanh(\beta |B|)$, and the closed form $Z'(1) = \prod_e (1 + \lambda_e)$.
- The $1/2$-lazy Metropolis subgraphs chain, its reversibility, and nonnegativity of the spectrum of a chain whose self-loop probabilities are at least $1/2$.
- Conductance and the lower bound on the spectral gap of a reversible chain in terms of conductance (or canonical-path congestion), and mixing time of a lazy chain from a start state of stationary probability at least $2^{-m}$.
- Canonical paths between spanning subgraphs and the encoding bound $2m\mu^{-4}$ on their congestion.
- The field-schedule ratio bound (the source's Lemma 4) and telescoping-product estimation with controlled relative variance.

## Depends on

None.

## Proof depends on

- [Conductance of a set for a Markov kernel](../../../../Probability/markov-chains/canonical-paths-and-multicommodity-flow/cheeger-s-inequality-the-easy-direction/conductance.md)
- [Cheeger's inequality for reversible Markov chains, upper bound](../../../../Probability/markov-chains/canonical-paths-and-multicommodity-flow/le-one-sub-sq-div-two-of-eigenvector.md)
- [Sinclair's Theorem 3: $\Phi \ge 1/(2\rho)$](../../../../Probability/markov-chains/canonical-paths-and-multicommodity-flow/sum-le-two-mul-of-path-load-le.md)
- [Sinclair's canonical-path bound on the spectral gap](../../../../Probability/markov-chains/canonical-paths-and-multicommodity-flow/one-le-mul-one-sub-of-eigenvector.md)
- [Mixing of a lazy reversible chain from its spectral gap](../../../../Probability/markov-chains/dirichlet-forms/is-mixed-at-of-le-spectral-gap.md)

## Sources

- M. Jerrum and A. Sinclair, "Polynomial-Time Approximation Algorithms for the Ising Model", SIAM Journal on Computing 22(5) (1993), 1087–1116, [https://doi.org/10.1137/0222066](https://doi.org/10.1137/0222066) (main theorem, the randomized approximation scheme for ferromagnetic Ising systems in the real-arithmetic model, stated in Section 1; the subgraph expansion and $Z'(1)$ in Section 2; the field schedule with steps of size at most $1/n$ and Lemma 4 in Section 3; the $1/2$-lazy subgraphs chain, its start at the empty subgraph, Theorem 6 and the conductance bound of Theorem 7 in Section 4).
