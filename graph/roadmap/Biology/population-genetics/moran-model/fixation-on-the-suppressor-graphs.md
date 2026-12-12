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

Use the weights $\sigma$ of the [lemma on the weighted potential](weighted-potential-on-the-suppressor-graphs.md); as $k \ge 36r \ge 28$, it applies. From a
single mutant at $x$, stop the process at the first time $\tau^x$ at which $\sigma$ is $0$ or at least $k$. The stopped
process $\sigma(M^x(t \wedge \tau^x))$ is a supermartingale by the lemma. For each $n$, optional stopping at the
bounded time $\tau^x \wedge n$ gives $\mathbb E\,\sigma(M^x(\tau^x \wedge n)) \le \sigma(x)$, and Markov's inequality
bounds by $\sigma(x)/k$ the probability that $\sigma \ge k$ by time $n$. Since $\sigma(V(H_{a,k})) \ge k$, a run that
fixes reaches $\sigma \ge k$ at a finite time, so the process fixes with probability at most $\sigma(x)/k$. Averaging over $x$ and using $k \ge 36r$, $a = \lceil 7r^2/2 \rceil$ and
$ak \le \sqrt{|V(H_{a,k})|}$ bounds the fixation probability by $\frac{19a}{9\sqrt{|V(H_{a,k})|}} <
\frac{10r^2}{\sqrt{|V(H_{a,k})|}}$.

## Proof depends on

- [The weighted potential does not increase in expectation on the suppressor graphs](weighted-potential-on-the-suppressor-graphs.md)
- [Optional stopping for supermartingales at a bounded stopping time](../../../Probability/martingales/optional-stopping-theorem/expected-stopped-value-le.md)
- [Markov's inequality](../../../Probability/concentration-inequalities/markov-s-inequality.md)

## Remarks

The source's claims beyond the statement above. "Theorem 4. There is an infinite family $\mathcal H$ of connected
undirected graphs such that for all $r > 1$, for all sufficiently large $H \in \mathcal H$,
$f_{H,r} \le 10r^2/|V(H)|^{1/2}$." (Section 1.2, Theorem 4.) "Theorem 4 now follows immediately, taking
$\mathcal H = \{H_{\lceil 7r^2/2\rceil,\lceil 36r\rceil} \mid r > 1\}$." (Section 8, after Theorem 63.) No settling
source backs a single family with this bound for every $r > 1$.

## Sources

- L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of the Moran process and algorithmic consequences", *Random Structures & Algorithms* 56 (2020), 597–647, doi:10.1002/rsa.20890 (checked with Crossref); read as arXiv:1804.02293v4, <https://arxiv.org/abs/1804.02293v4>: Section 8, Theorem 63 and its proof.
