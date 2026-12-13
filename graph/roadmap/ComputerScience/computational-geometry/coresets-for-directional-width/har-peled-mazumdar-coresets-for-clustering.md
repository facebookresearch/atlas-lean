# Har-Peled–Mazumdar coresets for k-means and k-median

For fixed dimension d, every set of n ≥ 2 points has a positively weighted subset of size O(k ε^(-d) log n) whose k-median or k-means cost is within a factor 1 ± ε of that of the whole set for every choice of k centres; this gives linear-time (1 + ε)-approximation algorithms for fixed k and ε.

**Theorem (Har-Peled and Mazumdar, 2004).** Fix $d \ge 1$; constants in $O(\cdot)$ depend only on $d$. For a finite set $S \subset \mathbb{R}^d$ with weights $w : S \to \{1, 2, 3, \ldots\}$ and a nonempty finite $C \subset \mathbb{R}^d$ let $\nu_C(S) = \sum_{s} w(s)\, \mathrm{dist}(s, C)$ and $\mu_C(S) = \sum_{s} w(s)\, \mathrm{dist}(s, C)^2$ (unit weights for an unweighted set). For an integer $k \ge 1$ and $0 < \varepsilon < 1$, $(S, w)$ is a *$(k, \varepsilon)$-coreset* of $P$ for $k$-median (resp. $k$-means) if $(1 - \varepsilon)\nu_C(P) \le \nu_C(S) \le (1 + \varepsilon)\nu_C(P)$ (resp. the same with $\mu$) for every $C$ with $|C| = k$. Let $P \subset \mathbb{R}^d$ have $n \ge 2$ points.

(i) For both objectives there is a $(k, \varepsilon)$-coreset $(S, w)$ with $S \subseteq P$ and $|S| = O(k \varepsilon^{-d} \log n)$; it is computed by a randomized algorithm in $O(n + k^5 \log^9 n)$ expected time, succeeding with high probability, in the real RAM with unit-cost floor, logarithm and hashing. If $P$ has at most $k$ points, $S = P$ with unit weights is an exact coreset.

(ii) For $0 < \varepsilon \le 1/2$, with the same model and guarantees, a set $X$ of $k$ points with $\nu_X(P) \le (1 + \varepsilon) \min_{|C| = k} \nu_C(P)$ is computed in $O(n + k^5 \log^9 n + \varrho k^2 \log^5 n)$ expected time, where $\varrho = \exp[O((1 + \log(1/\varepsilon))/\varepsilon)^{d-1}]$, and one with $\mu_X(P) \le (1 + \varepsilon) \min_{|C| = k} \mu_C(P)$ in $O(n + k^5 \log^9 n + k^{k+2} \varepsilon^{-(2d+1)k} \log^{k+1} n\, \log^k(1/\varepsilon))$ expected time. These are the bounds of the original paper; later near-linear and dimension-independent coreset constructions are different results.

## Expansion

Coresets from a rough solution. Let $A = \{x_1, \dots, x_m\}$ satisfy $\nu_A(P) \le c\, \nu_{\mathrm{opt}}$ for a constant $c$ (a randomized bicriteria algorithm gives $m = O(k \log^{O(1)} n)$). If $\nu_A(P) = 0$, then $P \subseteq A$ and $P$ itself is an exact coreset. Otherwise let $R = \nu_A(P)/(cn)$ and $P_i$ the points nearest to $x_i$; around each $x_i$ build an exponential grid of nested cubes of sides $R 2^j$, $0 \le j \le \lceil 2 \log_2(cn) \rceil$, each ring divided into cells of side $\varepsilon R 2^j/(10 c d)$, and replace the points of $P_i$ in a cell by one of them weighted by their number; this gives $O(m \varepsilon^{-d} \log n)$ points. For $k$-median, $|\mathrm{dist}(p, Y) - \mathrm{dist}(p', Y)| \le \|p - p'\|$ for the representative $p'$ of $p$ and any centre set $Y$, and $\|p - p'\|$ is at most $\varepsilon R/(10c)$ or $\varepsilon\, \mathrm{dist}(p, A)/(10c)$, so the total error is at most $(2\varepsilon/(10c))\nu_A(P) \le \varepsilon\, \nu_{\mathrm{opt}} \le \varepsilon\, \nu_Y(P)$.

For $k$-means the quadratic cost is handled separately: $|\mathrm{dist}(p, B)^2 - \mathrm{dist}(p', B)^2| = |\mathrm{dist}(p, B) - \mathrm{dist}(p', B)|\,(\mathrm{dist}(p, B) + \mathrm{dist}(p', B))$, and splitting the points into those close to both $A$ and $B$, those closer to $B$, and those closer to $A$ charges the error to $\varepsilon\mu_A(P)$ and $\varepsilon\mu_B(P)$, with $R = \sqrt{\mu_A(P)/(cn)}$. Iterating (coreset of a coreset) brings the size down to $O(k \varepsilon^{-d} \log n)$. For (ii), compute a coreset with accuracy a constant fraction of $\varepsilon$ and a small candidate centroid set, then solve the problem on the coreset with the Kolliopoulos–Rao algorithm (median) or by enumeration over centroid sets in the style of Matoušek (means), so that the errors compose to $1 + \varepsilon$.

Key unstated prerequisites needed before this node is ready for formalization:

- Constant-factor bicriteria approximations for $k$-median and $k$-means computed in near-linear time
- Exponential grids around approximate centres and the snapping error bound via the triangle inequality
- The three-way splitting argument for the squared-distance error
- Approximate centroid sets and exact or approximate solvers on small weighted point sets

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Har-Peled and S. Mazumdar, "On coresets for k-means and k-median clustering", *Proceedings of the 36th ACM Symposium on Theory of Computing* (STOC 2004), 291–300, [https://doi.org/10.1145/1007352.1007400](https://doi.org/10.1145/1007352.1007400) (coreset constructions from an approximate clustering and the resulting approximation algorithms; numbered as in the full version below).
- S. Har-Peled and S. Mazumdar, "Coresets for k-means and k-median clustering and their applications", authors' full version, arXiv:1810.12826, [https://arxiv.org/abs/1810.12826](https://arxiv.org/abs/1810.12826) (Lemma 3.2, Theorems 3.3 and 3.4, Lemma 5.1 and Theorem 6.2 for (i); Theorems 5.5 and 6.5 for (ii); Table 1 for the expected-time and high-probability guarantees).
