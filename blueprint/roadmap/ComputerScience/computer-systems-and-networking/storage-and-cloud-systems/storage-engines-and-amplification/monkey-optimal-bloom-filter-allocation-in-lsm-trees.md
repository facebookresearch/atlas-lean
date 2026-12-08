# Monkey optimal Bloom-filter allocation across LSM-tree levels

Allocating exponentially more Bloom-filter bits per entry to smaller upper levels of an LSM-tree—so that each level's false-positive rate scales proportionally to its capacity—minimizes expected zero-result point-lookup I/Os for a fixed memory budget and removes the factor of $L$ suffered by uniform filters.

Consider a leveled [LSM-tree](lsm-tree-leveled-and-tiered-compaction-model.md) with $L \ge 1$ levels, size ratio $T \ge 2$, and $n_i = N \frac{T - 1}{T} T^{-(L - i)}$ entries at level $i \in \{1, \dots, L\}$ (so $\sum_{i=1}^L n_i = N(1 - T^{-L}) \le N$). Equip level $i$ with an optimal [Bloom filter](../../../data-structures/hashing/bloom-filter/bloom-filter.md) having false-positive rate $p_i \in (0, 1]$, which under the standard [exponential Bloom-filter approximation](../../../data-structures/hashing/bloom-filter/exp-approx.md) requires $m_i = -n_i \ln(p_i) / (\ln 2)^2$ bits of main memory. Given a total filter memory budget $M_{\mathrm{f}} > 0$ bits, the expected number of unnecessary disk I/Os for a zero-result point lookup is $R = \sum_{i=1}^L p_i$.

**Theorem (Dayan–Athanassoulis–Idreos, Monkey Optimization).** Minimize $R = \sum_{i=1}^L p_i$ over $p_1, \dots, p_L \in (0, 1]$ subject to $\sum_{i=1}^L m_i \le M_{\mathrm{f}}$.

**1. Exponentially graded FPR optimality.** At the unique KKT optimum, there exists a cutoff $L_{\mathrm{f}} \in \{0, 1, \dots, L\}$ such that levels $i > L_{\mathrm{f}}$ carry no filter ($p_i = 1$), while on all filtered levels $1 \le i \le L_{\mathrm{f}}$ the optimal false-positive rates are strictly proportional to level sizes:

$$
\frac{p_i}{n_i} = \text{const} \iff p_i = \frac{p_{L_{\mathrm{f}}}}{T^{L_{\mathrm{f}} - i}} \qquad (1 \le i \le L_{\mathrm{f}}).
$$

**2. Elimination of the $L$ factor.** When all $L$ levels are filtered ($L_{\mathrm{f}} = L$) with average $b = M_{\mathrm{f}} / N$ bits per entry, Monkey's optimal zero-result lookup cost satisfies

$$
R_{\mathrm{Monkey}} = O\!\left(e^{-b (\ln 2)^2}\right),
$$

strictly improving by a factor of $\Theta(L)$ over uniform bit allocation ($p_1 = \dots = p_L = e^{-b (\ln 2)^2}$), which incurs $R_{\mathrm{uniform}} = L \cdot e^{-b (\ln 2)^2}$. (For tiered LSM-trees with $T - 1$ runs per level, the same proportionality $p_i = p_{L_{\mathrm{f}}} / T^{L_{\mathrm{f}} - i}$ minimizes $R = (T - 1)\sum_{i=1}^L p_i$.)

## Proof sketch

Substituting $b_i = -\ln(p_i) / (\ln 2)^2 \ge 0$ makes the objective $R(b) = \sum_{i=1}^L e^{-b_i (\ln 2)^2}$ strictly convex on the convex polytope $\{b \ge 0 : \sum_{i=1}^L n_i b_i \le M_{\mathrm{f}}\}$. The KKT stationarity condition for every active (filtered) level $i$ ($b_i > 0$, i.e., $p_i < 1$) is $-(\ln 2)^2 p_i + \lambda n_i = 0$ for a single Lagrange multiplier $\lambda > 0$, yielding $p_i = \frac{\lambda}{(\ln 2)^2} n_i \propto T^i$. Inactive levels have $b_i = 0$ ($p_i = 1$) and occur on a suffix $i > L_{\mathrm{f}}$ because $n_i$ increases with $i$. When $L_{\mathrm{f}} = L$, the geometric sum $\sum_{i=1}^L p_i = p_L \sum_{j=0}^{L-1} T^{-j} < \frac{T}{T-1} p_L$, while

$$
\sum_{i=1}^L n_i \ln(p_i) = \left(\sum_{i=1}^L n_i\right)\ln p_L - (\ln T) \sum_{i=1}^L (L - i) n_i
$$

equals $-(\ln 2)^2 b N$ at a tight budget. Since $(\ln T)\sum_{i=1}^L (L - i) n_i \le N (\ln T) \sum_{j \ge 0} j \frac{T - 1}{T} T^{-j} = O(N \ln T / (T - 1))$ and $N \ge \sum_{i=1}^L n_i \ge N/2$, this gives $\ln p_L \le -(\ln 2)^2 b \frac{N}{\sum_i n_i} + O\bigl(\frac{\ln T}{T - 1}\bigr) \le -(\ln 2)^2 b + O(1)$, so $p_L = O(e^{-b(\ln 2)^2})$ and $R_{\mathrm{Monkey}} = O(e^{-b(\ln 2)^2})$.

## Depends on

- [Log-structured merge-tree model and leveled versus tiered compaction](lsm-tree-leveled-and-tiered-compaction-model.md)
- [Bloom filter](../../../data-structures/hashing/bloom-filter/bloom-filter.md)
- [Exponential approximation of the Bloom filter false-positive rate](../../../data-structures/hashing/bloom-filter/exp-approx.md)
- [The optimal number of hash functions](../../../data-structures/hashing/bloom-filter/exp-approx-optimal.md)
- [Exponential approximation at the optimal number of hash functions](../../../data-structures/hashing/bloom-filter/exp-approx-at-optimum.md)

## Proof depends on

- [Log-structured merge-tree model and leveled versus tiered compaction](lsm-tree-leveled-and-tiered-compaction-model.md)
- [Exponential approximation of the Bloom filter false-positive rate](../../../data-structures/hashing/bloom-filter/exp-approx.md)
- [The optimal number of hash functions](../../../data-structures/hashing/bloom-filter/exp-approx-optimal.md)
- [Exponential approximation at the optimal number of hash functions](../../../data-structures/hashing/bloom-filter/exp-approx-at-optimum.md)

## Sources

- N. Dayan, M. Athanassoulis and S. Idreos, "Monkey: Optimal Navigable Key-Value Store", *Proceedings of ACM SIGMOD '17*, 2017, pp. 79–94, [doi:10.1145/3035918.3064054](https://doi.org/10.1145/3035918.3064054), Sections 4.1–4.2, Equations (3)–(7) and Appendix B.
- N. Dayan, M. Athanassoulis and S. Idreos, "Optimal Bloom Filters and Adaptive Merging for LSM-Trees", *ACM Transactions on Database Systems* 43(4):Article 16, 2018, [doi:10.1145/3276980](https://doi.org/10.1145/3276980), Section 4.
