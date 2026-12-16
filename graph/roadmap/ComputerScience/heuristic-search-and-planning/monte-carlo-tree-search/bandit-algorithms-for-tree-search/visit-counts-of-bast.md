# Visit counts of BAST

Let $D \ge 1$ and $0 < \beta < 1$, let $N = 2^{D+1} - 1$, and run [BAST](bast.md) on the binary tree of depth $D$ with
smoothness coefficients $\delta_0, \dots, \delta_{D-1} > 0$ and any rule among tied children. Assume that there is a
path of optimal nodes $o_0, o_1, \dots, o_D$ from the root, $o_{d+1}$ a child of $o_d$, such that for every $d < D$
every leaf $j$ below $o_d$ has $\mu^* - \mu_j \le \delta_d$. For $g > 0$ let $n_0(g)$ be the least integer $m \ge 1$
with

$$
m > \frac{2}{g^2} \log\Big(\frac{2N\, m(m+1)}{\beta}\Big),
$$

and let $I$ be the set of nodes $i$ of depth $d_i < D$ with $\Delta_i > \delta_{d_i}$. For every sub-optimal node $i$,
define $N_i$ by induction from the leaves: $N_i = n_0(\Delta_i)$ if $i$ is a leaf, and, if $i$ has children $i_1$ and
$i_2$,

$$
N_i = N_{i_1} + N_{i_2} \ \text{ if } i \notin I, \qquad
N_i = \min\big(N_{i_1} + N_{i_2},\ n_0(\Delta_i - \delta_{d_i})\big) \ \text{ if } i \in I.
$$

Then with probability at least $1 - \beta$, for every $n \ge 1$, every sub-optimal node $i$ has been visited at most
$N_i$ times in the first $n$ rounds.

## Depends on

- [BAST, the bandit algorithm for smooth trees](bast.md)
- [Bandit tree search on a binary tree](bandit-tree-search.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Proof depends on

- [Conditional Hoeffding lemma](../../../../Probability/concentration-inequalities/azuma-s-inequality/has-cond-subgaussian-mgf-of-mem-icc-of-c.md)
- [Partial sums of conditionally sub-Gaussian increments are sub-Gaussian](../../../../Probability/concentration-inequalities/adaptive-martingale-tail-bounds/has-subgaussian-mgf-sum-range-add-one-of.md)
- [Markov's inequality](../../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)

The source works on the event that, for every node $i$ and every $s \ge 1$, the mean of the rewards of the first $s$
rounds through $i$ is within $c_s$ of the average value of the leaves those rounds reach, which Azuma's
inequality and a sum over the nodes and counts put at probability at least $1 - \beta$. On that event the bounds of
the nodes $o_d$ are at least $\mu^*$. A node that is chosen after $m \ge 1$ visits then has a bound at least $\mu^*$,
which bounds the count of a leaf as for Flat UCB, and, through the second term of the bound, the count of a node of
$I$; induction from the leaves up gives the rest (Section 5, Theorem 3 and its proof, pp. 6–7).

## Remarks

The source's claims beyond the statement above. Coquelin and Munos state the counts in closed form,
$N_i = \frac{6}{\Delta_i^2} \log\frac{4N}{\beta \Delta_i^2}$ for a leaf and
$\frac{6}{(\Delta_i - \delta_{d_i})^2} \log\frac{4N}{\beta (\Delta_i - \delta_{d_i})^2}$ in place of
$n_0(\Delta_i - \delta_{d_i})$ (Theorem 3, p. 6), passing to these forms through an upper bound on $n_0$ that they give
without proof (p. 6). The source states this without proof. They expect a node $i$ of $I$ to be visited at most of order
$1/(\Delta_i - \delta_{d_i})^2$ times, up to logarithmic factors, whatever the number of leaves below it (p. 7).

## Sources

- P.-A. Coquelin and R. Munos, "Bandit algorithms for tree search", in *Proceedings of the 23rd Conference on Uncertainty in Artificial Intelligence (UAI 2007)*, Vancouver, 2007; the version read is the HAL deposit, cited by the pages of its PDF file, whose first page is HAL's cover, <https://inria.hal.science/inria-00150207v1>: Section 5, Assumption A* (p. 6), Theorem 3 (p. 6) and its proof (pp. 6–7), and Proposition 1, Azuma's inequality (p. 4).
  - **The assumption.** Assumption A* asks, for each depth $d < D$, for one optimal node of depth $d$ whose leaves are all within $\delta_d$ of $\mu^*$ (p. 6). The proof needs these nodes to form a path from the root, and the source's text before the assumption speaks of the optimal path that the proof follows. The proof also uses the coefficients $\delta_d$ of BAST's bounds, which the assumption then constrains; as printed, the assumption only asks that some positive $\delta_d$ exist, which $\delta_d = 1$ always satisfies. The page states that reading.
  - **The counts.** The page states the bound that the proof establishes, before its closed forms.
  - **Proposition 1.** The conference version states Azuma's inequality for increments with $0 \le Y_t \le d_t$, which together with a zero conditional mean forces $Y_t = 0$. The inequality holds, and the proof uses it, for increments that lie in an interval of length $d_t$ fixed by the past, here $d_t = 1$.
  - **Ties.** The proof uses only that each chosen child has a largest bound, so the bound holds for every rule among tied children.
