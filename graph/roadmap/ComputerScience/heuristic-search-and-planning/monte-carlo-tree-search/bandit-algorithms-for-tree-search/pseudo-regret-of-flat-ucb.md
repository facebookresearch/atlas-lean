# Pseudo-regret of Flat UCB

Let $D \ge 1$ and $0 < \beta < 1$, and run [Flat UCB](flat-ucb.md) on the binary tree of depth $D$, with any rule among
tied children. For $g > 0$ let $n_0(g)$ be the least integer $m \ge 1$ with

$$
m > \frac{2}{g^2} \log\Big(\frac{2^{D+1}\, m(m+1)}{\beta}\Big).
$$

Then with probability at least $1 - \beta$, for every $n \ge 1$, every sub-optimal leaf $i$ has been visited at most
$n_0(\Delta_i)$ times in the first $n$ rounds, and so

$$
\bar R_n \le \sum_{i \in S} \Delta_i\, n_0(\Delta_i),
$$

where $S$ denotes the sub-optimal leaves.

## Depends on

- [Flat UCB](flat-ucb.md)
- [Bandit tree search on a binary tree](bandit-tree-search.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Proof depends on

- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)

The source works on the event that, for every leaf $j$ and every $s \ge 1$, the mean of the first $s$ rewards of leaf
$j$ is within $\sqrt{\log(1/\beta_s)/(2s)}$ of $\mu_j$; Hoeffding's inequality for each leaf and each count, summed,
puts its probability at least $1 - \beta$. On that event, a sub-optimal leaf that is chosen after $m \ge 1$ visits
has $\Delta_i \le 2\sqrt{\log(1/\beta_m)/(2m)}$, so it is no longer chosen once its count reaches $n_0(\Delta_i)$
(Section 4, the proof of Theorem 2, pp. 5–6).

## Remarks

The source's claims beyond the statement above. Coquelin and Munos state Theorem 2 in the closed form
$\bar R_n \le 6 \sum_{i \in S} \frac{1}{\Delta_i} \log\frac{2^{D+2}}{\Delta_i^2 \beta} \le 6\, \frac{2^D}{\Delta} \log\frac{2^{D+2}}{\Delta^2 \beta}$,
with $\Delta$ the smallest gap of a sub-optimal leaf (p. 5), which they deduce from the bound above through an upper
bound on $n_0(\Delta_i)$ that they give without proof (p. 6). The source states this without proof. They note that the
bounds of Flat UCB are true upper bounds of the leaf values with high probability, and that its regret still grows
exponentially with $D$ (p. 6).

## Sources

- P.-A. Coquelin and R. Munos, "Bandit algorithms for tree search", in *Proceedings of the 23rd Conference on Uncertainty in Artificial Intelligence (UAI 2007)*, Vancouver, 2007; the version read is the HAL deposit, cited by the pages of its PDF file, whose first page is HAL's cover, <https://inria.hal.science/inria-00150207v1>: Section 4, Theorem 2 (p. 5) and its proof (pp. 5–6). The page states the bound that the proof establishes, before its closed form, and holds for any rule among tied children, since the proof uses only that the chosen leaf has a largest bound.
