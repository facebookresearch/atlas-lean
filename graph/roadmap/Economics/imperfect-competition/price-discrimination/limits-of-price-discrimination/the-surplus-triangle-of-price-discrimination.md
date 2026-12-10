# The surplus triangle of price discrimination

Take a [monopoly market with finitely many values](segmentations-of-a-market-with-finitely-many-values.md) with
aggregate market $x^*$, maximum feasible surplus $w^*$ and uniform-price producer surplus $\pi^*$. The pairs of producer
and consumer surplus $(\Pi(\sigma, \phi), U(\sigma, \phi))$ attained by segmentations $\sigma$ of $x^*$ with optimal pricing
strategies $\phi$ are exactly the points of the triangle

$$T = \{(\pi, u) : \pi \ge \pi^*, \ u \ge 0, \ \pi + u \le w^*\}.$$

## Proof

*Every outcome lies in $T$.* Each term $\phi_k(x) x_j (v_j - v_k)$ of $U$ has $j \ge k$, so $U \ge 0$. The total
$U + \Pi = \sum_x \sigma(x) \sum_k \phi_k(x) \sum_{j \ge k} x_j v_j$ is at most
$\sum_x \sigma(x) \sum_j x_j v_j = w^*$. If $\phi_k(x) > 0$, then $v_k$ is optimal for $x$ and
$R_k(x) \ge R_{i^*}(x)$; so $\Pi \ge \sum_x \sigma(x) R_{i^*}(x) = R_{i^*}(x^*) = \pi^*$ by the linearity of $R_{i^*}$.

*Every point of $T$ is attained.* Since

$$\pi^* = v^* \sum_{j \ge i^*} x_j^* \le \sum_{j \ge i^*} x_j^* v_j \le w^*,$$

$T$ is the triangle with vertices $(\pi^*, w^* - \pi^*)$, $(\pi^*, 0)$ and $(w^*, 0)$. By
[minimum and maximum pricing in extremal segmentations](minimum-and-maximum-pricing-in-extremal-segmentations.md), an
extremal segmentation with the minimum and maximum pricing rules attains the first two. Perfect discrimination
attains the third: the segments are the unit markets $e_j$ with all consumers at value $v_j$, weighted by $x_j^*$ for
$x_j^* > 0$, each priced at $v_j$, which is optimal there; every consumer pays her value, so $\Pi = w^*$ and $U = 0$.
Finally, outcomes can be mixed: given segmentations $\sigma_1, \sigma_2, \sigma_3$ of $x^*$ with optimal $\phi_1, \phi_2,
\phi_3$ and weights $\lambda_m \ge 0$ summing to $1$, $\sigma = \sum_m \lambda_m \sigma_m$ is a segmentation of $x^*$, and
$\phi(x) = \sum_m \lambda_m \sigma_m(x) \phi_m(x) / \sigma(x)$ (the sum over the $m$ with $x$ in the support of
$\sigma_m$) is an optimal pricing strategy for it, as a mixture of probability vectors that put weight only on optimal
prices. Both surpluses are linear in the products $\sigma(x) \phi_k(x)$, so
$(\Pi, U)(\sigma, \phi) = \sum_m \lambda_m (\Pi, U)(\sigma_m, \phi_m)$, and every point of $T$, a convex combination of
the three vertices, is attained.

## Depends on

- [Segmentations of a monopoly market with finitely many values](segmentations-of-a-market-with-finitely-many-values.md)

## Proof depends on

- [Minimum and maximum pricing in extremal segmentations](minimum-and-maximum-pricing-in-extremal-segmentations.md)

## Sources

- D. Bergemann, B. Brooks and S. Morris, "The limits of price discrimination", *American Economic Review*
  105(3):921–957, 2015, <https://doi.org/10.1257/aer.20130848>. Read in the published article; section, result and
  equation numbering and page numbers are the article's. Section IIB, Theorem 1 (Surplus Triangle: "There exists a segmentation and optimal pricing rule with consumer
  surplus $u$ and producer surplus $\pi$ if and only if $u \ge 0$, $\pi \ge \pi^*$, and $u + \pi \le w^*$") and its
  proof, pp. 936–937, with the perfect-discrimination segmentation (1), pp. 930–931.
