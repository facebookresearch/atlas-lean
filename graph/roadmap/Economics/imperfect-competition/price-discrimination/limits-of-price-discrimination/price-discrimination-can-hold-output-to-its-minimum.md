# Price discrimination can hold output to its minimum

Take a [monopoly market with finitely many values](segmentations-of-a-market-with-finitely-many-values.md) with aggregate market $x^*$ and uniform-price producer surplus $\pi^* = \max_i R_i(x^*)$. Write
$T(i) = \sum_{j \ge i} x_j^* v_j$, with $T(K+1) = 0$, let $\underline{i}$ be the largest index with
$T(\underline{i}) \ge \pi^*$, and let $\underline{\beta} \in (0, 1]$ solve

$$\underline{\beta}\, x_{\underline{i}}^* v_{\underline{i}} + T(\underline{i} + 1) = \pi^*.$$

Set

$$\underline{q} = \underline{\beta}\, x_{\underline{i}}^* + \sum_{j > \underline{i}} x_j^* .$$

1. Every segmentation of $x^*$ with an optimal pricing strategy has output at least $\underline{q}$.
2. Some segmentation of $x^*$ with an optimal pricing strategy has producer surplus $\pi^*$, consumer surplus $0$ and
   output $\underline{q}$.

## Proof

Since $T(1) = w^* \ge \pi^* > 0 = T(K+1)$, the index $\underline{i}$ exists, and $T(\underline{i} + 1) < \pi^* \le
T(\underline{i})$ gives $x_{\underline{i}}^* > 0$ and a unique $\underline{\beta} \in (0, 1]$.

*Part 1.* By [the surplus triangle](the-surplus-triangle-of-price-discrimination.md), total surplus $\Pi + U$ is at
least $\pi^*$. It is the total value of the consumers who buy, a mass $Q$ of consumers drawn from $x^*$. The largest
total value of a mass $Q$ of consumers is that of the mass $Q$ with the highest values, a continuous and strictly
increasing function of $Q$ that equals $\pi^*$ at $Q = \underline{q}$. So $Q \ge \underline{q}$.

*Part 2.* Use one segment for each $k \ge \underline{i}$ with $a_k > 0$, where $a_k = x_k^*$ for $k > \underline{i}$
and $a_{\underline{i}} = \underline{\beta} x_{\underline{i}}^*$, priced at $v_k$, with the mass $a_k$ at value $v_k$ at
its top. Then $\sum_k v_k a_k = \pi^*$. The remaining consumers, the mass
$n_{\underline{i}} = (1 - \underline{\beta}) x_{\underline{i}}^*$ at $v_{\underline{i}}$ and $n_j = x_j^*$ at $v_j$ for
$j < \underline{i}$, are added below the tops, in the order $j = \underline{i}, \underline{i} - 1, \dots, 1$, to the
segments $k > j$. Write $S_k(j)$ for the mass of segment $k$ with values at least $v_j$; the price $v_k$ is optimal in
segment $k$ when $v_j S_k(j) \le v_k a_k$ for every $j < k$, since no consumer in it values the good above $v_k$. For
$\underline{i} < j < k$ this holds because $S_k(j) = a_k$. When type $j$ is added, segment $k > j$ has room
$c_k = v_k a_k / v_j - S_k(j+1)$, which is nonnegative: $S_k(j+1) = a_k$ or, by the condition already met at $j+1$,
$v_j S_k(j+1) < v_{j+1} S_k(j+1) \le v_k a_k$. The rooms suffice:

- for $j = \underline{i}$, $\sum_{k > \underline{i}} c_k \ge n_{\underline{i}}$ reads

    $$\pi^* - v_{\underline{i}} a_{\underline{i}} \ge v_{\underline{i}} (\sum_{k > \underline{i}} x_k^* + n_{\underline{i}}),$$

    that is, $\pi^* \ge R_{\underline{i}}(x^*)$;

- for $j < \underline{i}$, every segment has $k > j$, the masses already placed are all of $x^*$ above $v_j$, and
  $\sum_k c_k \ge n_j$ reads $\pi^* \ge v_j \sum_{l \ge j} x_l^* = R_j(x^*)$.

Both hold since $\pi^* = \max_i R_i(x^*)$. Splitting $n_j$ among the segments in proportion to their rooms keeps
$v_j S_k(j) \le v_k a_k$. In the resulting segmentation of $x^*$, every price is optimal in its segment, only the
consumers at the tops buy, each paying her value, so consumer surplus is $0$, producer surplus is
$\sum_k v_k a_k = \pi^*$, and output is $\sum_k a_k = \underline{q}$.

## Depends on

- [Segmentations of a monopoly market with finitely many values](segmentations-of-a-market-with-finitely-many-values.md)

## Proof depends on

- [The surplus triangle of price discrimination](the-surplus-triangle-of-price-discrimination.md)

## Sources

- D. Bergemann, B. Brooks and S. Morris, "The limits of price discrimination", *American Economic Review*
  105(3):921–957, 2015, <https://doi.org/10.1257/aer.20130848>. Read in the published article; section, result and
  equation numbering and page numbers are the article's. Section IID: the critical valuation $v_{\underline{i}}$, $\underline{\beta}$ and the output lower bound
  $\underline{q}$ from (6), p. 943; Lemma 2 (Extremal Markets with Output Constraints) and Proposition 3 (Quantity
  Minimizing Segmentation), p. 945, with the proof of Proposition 3, p. 946, and of Lemma 2 in the Appendix,
  p. 954. The article argues the lower bound in words; this page proves it. The article derives attainment from
  Lemma 2; this page constructs the segmentation directly and checks it through the two room inequalities.
