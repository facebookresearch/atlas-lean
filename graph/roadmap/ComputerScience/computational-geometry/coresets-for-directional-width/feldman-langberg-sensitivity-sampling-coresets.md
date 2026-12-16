# Feldman–Langberg sensitivity-sampling framework for coresets

Sampling functions with probability proportional to integer upper bounds on their sensitivities, and reweighting each draw by the inverse of its expected number of occurrences, gives with high probability an ε-coreset for all queries at once; for k-median in R^d this yields coresets whose size does not depend on n.

**Theorem (Feldman and Langberg, 2011).** Let $X$ be a set and $F$ a finite family of $n \ge 1$ functions $X \to [0, \infty)$, with $\mathrm{cost}(F, x) = \sum_{f \in F} f(x)$. Let $m : F \to \{1, 2, 3, \ldots\}$ satisfy $n\, f(x) \le m(f)\, \mathrm{cost}(F, x)$ for all $f \in F$ and $x \in X$ (an integer upper bound on $n$ times the sensitivity $\sup_x f(x)/\mathrm{cost}(F, x)$, the supremum over $x$ with positive cost). Put $M = \sum_{f} m(f) \ge n$, and let $D$ be the VC-dimension, assumed finite, of the range space on $F$ with ranges $\{f \in F : f(x) \le r\, m(f)\}$ for $x \in X$ and $r \ge 0$.

(i) Let $0 < \varepsilon < 1/4$, $0 < \delta < 1$, $\varepsilon' = \varepsilon n / M$, and let $N$ be an integer with $N \ge (16/\varepsilon'^2)\bigl(2D \ln(10/\varepsilon') + \ln(4/\delta)\bigr)$. Draw $f_1, \dots, f_N$ independently with $\Pr[f_j = f] = m(f)/M$, and set $\mathrm{cost}_S(x) = \sum_{j=1}^{N} \frac{M}{N\, m(f_j)}\, f_j(x)$. Then with probability at least $1 - \delta$, simultaneously for every $x \in X$, $|\mathrm{cost}_S(x) - \mathrm{cost}(F, x)| \le \varepsilon\, \mathrm{cost}(F, x)$. With $m(f) = \max\{1, \lceil n \sigma(f) \rceil\}$ for sensitivities $\sigma(f)$ of total $T = \sum_f \sigma(f)$ one has $M/n \le T + 1$, so $N = O\bigl((T+1)^2 \varepsilon^{-2} (D \log((T+1)/\varepsilon) + \log(1/\delta))\bigr)$ suffices.

(ii) For $k$-median in $\mathbb{R}^d$: given $n$ points $P \subset \mathbb{R}^d$, an integer $k \ge 1$ and $0 < \varepsilon, \delta < 1/2$, a randomized algorithm computes $Z \subseteq P$ with $|Z| = O\bigl((dk + \log(1/\delta))/\varepsilon^2\bigr)$ and real weights $w : Z \to \mathbb{R}$, some of which may be negative, such that with probability at least $1 - \delta$, for every $k$-tuple $x = (x_1, \dots, x_k)$ of points of $\mathbb{R}^d$, $\bigl|\sum_{p \in P} \mathrm{dist}(p, x) - \sum_{p \in Z} w(p)\, \mathrm{dist}(p, x)\bigr| \le \varepsilon \sum_{p \in P} \mathrm{dist}(p, x)$, where $\mathrm{dist}(p, x) = \min_i \|p - x_i\|$; the size does not depend on $n$.

## Expansion

Proof of (i). Let $\Omega = \{(f, i) : f \in F,\ 1 \le i \le m(f)\}$, so $|\Omega| = M$, with the uniform distribution $\mu$; drawing $\omega_j \in \Omega$ uniformly and taking its first coordinate realizes the sampling rule. For fixed $x$ put $g_\omega = f(x)/m(f)$ for $\omega = (f, i)$; then $\sum_{\omega} g_\omega = \mathrm{cost}(F, x)$, $\mathrm{cost}_S(x) = (M/N) \sum_j g_{\omega_j}$, and $g_\omega \le r^* := \mathrm{cost}(F, x)/n$ by the hypothesis on $m$. The ranges $R_{x,t} = \{\omega : g_\omega \le t\}$ have VC-dimension $D$ on $\Omega$ (two copies of the same $f$ lie in the same ranges, so a shattered set uses distinct functions). By the uniform convergence theorem for classes of VC-dimension $D$, with probability at least $1 - \delta$ the empirical measure $\nu$ of the sample satisfies $|\nu(R) - \mu(R)| < \varepsilon'$ for every range $R$. By the layer-cake formula, $\frac{1}{M}\sum_\omega g_\omega = \int_0^{r^*} (1 - \mu(R_{x,t}))\,dt$ and $\frac{1}{N}\sum_j g_{\omega_j} = \int_0^{r^*} (1 - \nu(R_{x,t}))\,dt$, so they differ by at most $\varepsilon' r^*$; multiplying by $M$ gives $|\mathrm{cost}(F, x) - \mathrm{cost}_S(x)| \le \varepsilon n r^* = \varepsilon\, \mathrm{cost}(F, x)$. If $\mathrm{cost}(F, x) = 0$ both sides vanish. The sample size depends on $M/n$ (the total of the upper bounds), not on the true total sensitivity, which is why the upper bounds must be accurate: inflating $m$ on irrelevant functions raises the required $N$.

Proof idea for (ii). Compute an $(O(1), O(k))$ bicriteria solution $B$ (a set of $O(k)$ centres whose cost is within a constant factor of the optimal $k$-median cost), set $m(p) = \lceil n\, \mathrm{dist}(p, B)/\mathrm{cost}(P, B) \rceil + 1$, sample $t$ points as in (i) with weights $M/(t\, m(p))$, and add each centre $b \in B$ with weight $(1 + 10\varepsilon)|P_b|$ minus the total sample weight of its cluster $P_b$ (which may be negative). The error is controlled by applying (i) to functions of the form $\mathrm{dist}(p, x) - \mathrm{dist}(b_p, x)$ shifted by a constant, whose range space has dimension $O(dk)$, giving the size $O((dk + \log(1/\delta))/\varepsilon^2)$.

Key unstated prerequisites needed before this node is ready for formalization:

- VC-dimension of range spaces and the uniform convergence ($\varepsilon$-approximation) theorem for i.i.d. samples
- The layer-cake identity $\sum_\omega g_\omega = \int_0^\infty |\{\omega : g_\omega > t\}|\,dt$ for nonnegative values
- Sensitivity upper bounds from a constant-factor bicriteria clustering, and the dimension bound $O(dk)$ for $k$-median distance functions

## Depends on

- [ε-net and ε-sample of a range space](../epsilon-nets-and-epsilon-samples/epsilon-net.md)

## Proof depends on

- [ε-net and ε-sample of a range space](../epsilon-nets-and-epsilon-samples/epsilon-net.md)
- [Existence of epsilon-approximations for classes of finite VC dimension](../../machine-learning/pac-learning/sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/epsilon-approximations-of-vc-classes.md)

## Sources

- D. Feldman and M. Langberg, "A unified framework for approximating and clustering data", *Proceedings of the 43rd ACM Symposium on Theory of Computing* (STOC 2011), 569–578, [https://doi.org/10.1145/1993636.1993712](https://doi.org/10.1145/1993636.1993712) (the sensitivity-sampling theorem and the k-median coreset theorem; numbered Theorem 4.1 and Theorems 4.8 and 16.4 in the full version below).
- D. Feldman and M. Langberg, "A unified framework for approximating and clustering data", authors' full version, arXiv:1106.1379, [https://arxiv.org/abs/1106.1379](https://arxiv.org/abs/1106.1379) (Theorem 4.1 and Theorem 6.8 for (i); Theorem 4.8, Figure 2 and Theorem 16.4(i) for (ii)).
