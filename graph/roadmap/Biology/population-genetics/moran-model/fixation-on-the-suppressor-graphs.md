# Fixation probability at most $10r^2/\sqrt n$ on the suppressor graphs

Let $r > 1$, let $a = \lceil 7r^2/2 \rceil$ and let $k \ge 36r$ be an integer. In the birth–death Moran process on the
[graph $H_{a,k}$](goldberg-lapinskas-richerby-suppressor-graphs.md) with mutant fitness $r$ and resident fitness $1$, started from a single mutant at a uniformly
random vertex, the [fixation probability](../../population-dynamics/evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-on-graphs/fixation-prob-2.md) is at most

$$\frac{10r^2}{\sqrt{|V(H_{a,k})|}}.$$

So, for each fixed $r > 1$, the connected undirected graphs $H_{\lceil 7r^2/2 \rceil, k}$, $k \ge 36r$, have
fixation probability $O(n^{-1/2})$ in their number $n$ of vertices.

## Depends on

- [The suppressor graphs $H_{a,k}$ of Goldberg, Lapinskas and Richerby](goldberg-lapinskas-richerby-suppressor-graphs.md)
- [Fixation probability of the birth-death Moran process with node-dependent fitness](../../population-dynamics/evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-on-graphs/fixation-prob-2.md)

## Proof sketch

Use the weights $\sigma$ of the [lemma on the weighted potential](weighted-potential-on-the-suppressor-graphs.md); as
$k \ge 36r \ge 28$, it applies. Let $P$ be the transition matrix and $u(S) = \min(\sigma(S), k)$. By the
[absorption properties of the process](../../population-dynamics/evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-on-graphs/fixation-prob-from-spec.md), $P$ is a stochastic matrix with $P(\emptyset, \emptyset) = 1$, and
$P^n(S, V)$ increases to the fixation probability $\rho(S)$ from $S$. The function $u$ is superharmonic for $P$ at every
state: where $0 < \sigma(S) < k$, $\sum_T P(S, T)\,u(T) \le \sum_T P(S, T)\,\sigma(T) \le \sigma(S) = u(S)$ by the
lemma; where $\sigma(S) \ge k$, $u(S) = k$ is the largest value of $u$; and $\sigma(S) = 0$ only for $S = \emptyset$,
which is absorbing. So [the iterates of a superharmonic function lie below it](../../../Probability/markov-chains/absorption-probabilities-of-finite-markov-chains/sum-pow-apply-mul-le-of-superharmonic.md):
$\sum_T P^n(\{x\}, T)\,u(T) \le u(\{x\}) \le \sigma(x)$ for every vertex $x$ and every $n$. As $u \ge 0$ and
$u(V) = k$ (the vertices of $V_3$ alone have weight $a^2k \cdot k \ge k$), this gives
$P^n(\{x\}, V) \le \sigma(x)/k$ for every $n$, hence $\rho(\{x\}) \le \sigma(x)/k$. Averaging over $x$ and using
$k \ge 36r$, $a = \lceil 7r^2/2 \rceil$ and $ak \le \sqrt{|V(H_{a,k})|}$ bounds the fixation probability by
$\frac{19a}{9\sqrt{|V(H_{a,k})|}} < \frac{10r^2}{\sqrt{|V(H_{a,k})|}}$. The source argues with the stopped process and
optional stopping instead; the bound $\sigma(x)/k$ on each fixation probability is the same.

## Proof depends on

- [The weighted potential does not increase in expectation on the suppressor graphs](weighted-potential-on-the-suppressor-graphs.md)
- [Absorption in the birth-death Moran process with node-dependent fitness](../../population-dynamics/evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-on-graphs/fixation-prob-from-spec.md)
- [The iterates of a superharmonic function lie below it](../../../Probability/markov-chains/absorption-probabilities-of-finite-markov-chains/sum-pow-apply-mul-le-of-superharmonic.md)

## Remarks

The source's claims beyond the statement above. "Theorem 4. There is an infinite family $\mathcal H$ of connected
undirected graphs such that for all $r > 1$, for all sufficiently large $H \in \mathcal H$,
$f_{H,r} \le 10r^2/|V(H)|^{1/2}$." (Section 1.2, Theorem 4.) "Theorem 4 now follows immediately, taking
$\mathcal H = \{H_{\lceil 7r^2/2\rceil,\lceil 36r\rceil} \mid r > 1\}$." (Section 8, after Theorem 63.) No settling
source backs a single family with this bound for every $r > 1$.

## Sources

- L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of the Moran process and algorithmic consequences", *Random Structures & Algorithms* 56 (2020), 597–647, doi:10.1002/rsa.20890 (checked with Crossref); read as arXiv:1804.02293v4, <https://arxiv.org/abs/1804.02293v4>: Section 8, Theorem 63 and its proof (the bound (34), $\mathbb P(M^x \text{ fixates}) \le \sigma(x)/k$, and
  the calculation after it).
