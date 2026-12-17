# Markets with a given optimal price are mixtures of extremal markets

Take a [monopoly market with finitely many values](segmentations-of-a-market-with-finitely-many-values.md), with
values $0 < v_1 < \cdots < v_K$, revenues $R_i$, the sets $X_k$ of markets for which $v_k$ is optimal, and the extremal
markets $x^S$.

1. For every nonempty $S \subseteq \{1, \dots, K\}$, $x^S$ is a market with support $S$, and
   $R_i(x^S) = v_{\min S}$ for $i \in S$ while $R_i(x^S) \le v_{\min S}$ for every $i$. So every $v_i$ with $i \in S$ is
   optimal for $x^S$.
2. If $v_k$ is optimal for $x$, then $x_k > 0$.
3. Every $x \in X_k$ is a convex combination of the markets $x^S$ with $k \in S$. Hence $X_k$ is the convex hull of
   the markets $x^S$ with $k \in S$.

## Proof

*Part 1.* Write $m = \min S$. The entries of $x^S$ are positive exactly on $S$. For $i \in S$ the sum
$\sum_{j \ge i} x_j^S$ telescopes over the elements of $S$ from $i$ upward to $v_m / v_i$, so $R_i(x^S) = v_m$; at
$i = m$ it shows $\sum_k x_k^S = 1$. For $i \notin S$: if $i < m$, then $R_i(x^S) = v_i < v_m$; if $i > \max S$, then
$R_i(x^S) = 0 < v_m$; otherwise $s < i < t$ for consecutive elements $s < t$ of $S$, the mass at or above $i$ equals
the mass at or above $t$, and $R_i(x^S) = (v_i / v_t) R_t(x^S) = (v_i / v_t) v_m < v_m$.

*Part 2.* If $x_k = 0$ and $k < K$, then $\sum_{j \ge k+1} x_j = \sum_{j \ge k} x_j$, so
$R_{k+1}(x) = (v_{k+1} / v_k) R_k(x)$, which exceeds $R_k(x)$ unless $R_k(x) = 0$. If $x_k = 0$ and $k = K$, then
$R_K(x) = 0$. Since $R_1(x) = v_1 > 0$, in each case $v_k$ is not optimal.

*Part 3.* Each $X_k$ is convex, being cut out of the simplex by the linear inequalities $R_k \ge R_i$, and by part 1 it
contains every $x^S$ with $k \in S$; so the hull is contained in $X_k$. The rest is by induction on the size of
$T = \operatorname{supp}(x)$ for $x \in X_k$, which contains $k$ by part 2. Write $m = \min T$ and
$\bar R = R_k(x) = \max_i R_i(x)$. All the mass of $x$ is at or above $m$, so $\bar R \ge R_m(x) = v_m$. Let
$\lambda = \min_{i \in T} x_i / x_i^T$, so $0 < \lambda \le 1$ and $x - \lambda x^T \ge 0$. If $\lambda = 1$, then
$x - x^T$ is nonnegative with entries summing to $0$, so $x = x^T$. Otherwise
$y = (x - \lambda x^T) / (1 - \lambda)$ is a market whose support is a proper subset of $T$, and

$$(1 - \lambda)(R_i(y) - R_k(y)) = R_i(x) - \bar R - \lambda (R_i(x^T) - v_m)$$

since $R_k(x^T) = v_m$ by part 1. This is at
most $0$ for every $i$:

- for $i \in T$, $R_i(x) \le \bar R$ and $R_i(x^T) = v_m$;
- for $i > \max T$, both revenues are $0$ and $\bar R - \lambda v_m \ge (1 - \lambda) v_m \ge 0$;
- for $i < m$, $R_i(x) = R_i(x^T) = v_i$ and $v_i (1 - \lambda) < v_m (1 - \lambda) \le \bar R - \lambda v_m$;
- for $s < i < t$ with $s < t$ consecutive in $T$, $R_i(x) = (v_i / v_t) R_t(x)$ and
    $R_i(x^T) = (v_i / v_t) v_m$, so

    $$R_i(x) - \lambda R_i(x^T) = (v_i / v_t)(R_t(x) - \lambda v_m) \le \bar R - \lambda v_m,$$

    using $R_t(x) \le \bar R$ and $\bar R - \lambda v_m \ge 0$.

So $y \in X_k$, by induction $y$ is a convex combination of markets $x^S$ with $k \in S \subseteq \operatorname{supp}(y)$,
and $x = \lambda x^T + (1 - \lambda) y$ is one with $k \in S \subseteq T$. When $|T| = 1$, $T = \{k\}$ and $x = x^{\{k\}}$.

## Depends on

- [Segmentations of a monopoly market with finitely many values](segmentations-of-a-market-with-finitely-many-values.md)

## Proof depends on

None.

## Sources

- D. Bergemann, B. Brooks and S. Morris, "The limits of price discrimination", *American Economic Review*
  105(3):921–957, 2015, <https://doi.org/10.1257/aer.20130848>. Read in the published article; section, result and
  equation numbering and page numbers are the article's. Section IIA: the extremal markets defined by (2)–(3), whose revenue at every price in $S$ is $\min S$, p. 932;
  Lemma 1 (Extremal Markets: "$X_k$ is equal to the convex hull of $\{x^S\}_{S \in \mathcal{S}_k}$") and its proof,
  which also shows that $x_i > 0$ whenever $v_i$ is optimal for $x$, pp. 933–934. The article proves the lemma by
  identifying the extreme points of $X_k$ through their binding constraints; this page proves it by peeling off the
  extremal market of the support, the step of the article's greedy construction in Section IIC, pp. 937–939.
