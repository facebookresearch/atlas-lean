# Minimum and maximum pricing in extremal segmentations

Take a [monopoly market with finitely many values](segmentations-of-a-market-with-finitely-many-values.md) with
aggregate market $x^*$, uniform price $v^* = v_{i^*}$, maximum feasible surplus $w^*$ and uniform-price producer surplus
$\pi^*$.

1. An extremal segmentation of $x^*$ exists.
2. In every extremal segmentation $\sigma$ of $x^*$, the minimum and the maximum pricing rules are optimal, and every
   optimal pricing strategy $\phi$ gives producer surplus $\Pi(\sigma, \phi) = \pi^*$.
3. Consumer surplus is $0$ under the maximum pricing rule and $w^* - \pi^*$ under the minimum pricing rule.
4. For each $i$ with $x_i^* > 0$, the expected net utility of a consumer with value $v_i$,

    $$u_i(\sigma, \phi) = \frac{1}{x_i^*} \sum_{x \in \operatorname{supp}(\sigma)} \sigma(x)\, x_i \sum_{k \le i}
    \phi_k(x) (v_i - v_k),$$

    is at least $\max(v_i - v^*, 0)$, the value it has at the uniform price $v^*$, under the minimum pricing rule, and is
    $0$, so at most that value, under the maximum pricing rule.

## Proof

By [the extremal-market decomposition](markets-with-a-given-optimal-price-are-mixtures-of-extremal-markets.md),
$x^* \in X_{i^*}$ is a convex combination $\sum_S \lambda_S x^S$ over sets $S$ containing $i^*$. The markets $x^S$
are distinct for distinct $S$, since $\operatorname{supp}(x^S) = S$, so $\sigma(x^S) = \lambda_S$ for $\lambda_S > 0$
is an extremal segmentation of $x^*$, which proves 1.

In a segment $x^S$ of an extremal segmentation, every $v_i$ with $i \in S$ is optimal, with the largest revenue
$v_{\min S}$. The minimum and maximum pricing rules charge $v_{\min S}$ and $v_{\max S}$, which are optimal. Since
$i^* \in S$, every optimal $\phi$ earns $\sum_k \phi_k(x^S) R_k(x^S) = R_{i^*}(x^S)$ in the segment, so by the linearity
of $R_{i^*}$,

$$\Pi(\sigma, \phi) = \sum_x \sigma(x) R_{i^*}(x) = R_{i^*}(x^*) = \pi^*.$$

This proves 2.

Under the maximum pricing rule only consumers with value $v_{\max S}$ buy in the segment $x^S$, and they pay their
value, so every term of $U$ and of $u_i$ is $0$. Under the minimum pricing rule every consumer in $x^S$ buys, so total
surplus $U + \Pi$ is $\sum_x \sigma(x) \sum_j x_j v_j = \sum_j x_j^* v_j = w^*$, and $U = w^* - \pi^*$ by 2. This proves
3.

For 4, a consumer with value $v_i$ is present in $x^S$ only if $i \in S$. Under the minimum pricing rule she pays
$v_{\min S} \le v_i$, and $v_{\min S} \le v_{i^*} = v^*$ since $i^* \in S$, so her net utility in each such segment is
$v_i - v_{\min S} \ge \max(v_i - v^*, 0)$. Averaging over the segments with the weights $\sigma(x) x_i / x_i^*$, which sum
to $1$, gives the bound.

## Depends on

- [Segmentations of a monopoly market with finitely many values](segmentations-of-a-market-with-finitely-many-values.md)

## Proof depends on

- [Markets with a given optimal price are mixtures of extremal markets](markets-with-a-given-optimal-price-are-mixtures-of-extremal-markets.md)

## Sources

- D. Bergemann, B. Brooks and S. Morris, "The limits of price discrimination", *American Economic Review*
  105(3):921–957, 2015, <https://doi.org/10.1257/aer.20130848>. Read in the published article; section, result and
  equation numbering and page numbers are the article's. Section IIA, the existence of a uniform profit preserving extremal segmentation as a consequence of Lemma 1,
  p. 934; Section IIB, Proposition 1 (Extremal Segmentations) and its proof, and the paragraph after it comparing
  consumer surplus conditional on each valuation, p. 935. The article states the pointwise comparison in words; this
  page writes the expected net utility of a value-$v_i$ consumer as $u_i$.
