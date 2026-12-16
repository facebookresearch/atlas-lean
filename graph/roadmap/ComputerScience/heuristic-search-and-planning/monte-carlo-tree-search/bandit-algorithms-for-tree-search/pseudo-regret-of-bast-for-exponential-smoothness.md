# Pseudo-regret of BAST for exponential smoothness

Let $D \ge 1$ and $0 < \beta < 1$, let $N = 2^{D+1} - 1$, let $\delta > 0$ and $0 < \gamma < 1$, let
$c = \log 2 / \log(1/\gamma)$, write $x^c$ for the
[real power](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md) of
$x > 0$, and run [BAST](bast.md) on the binary tree of depth $D$ with the smoothness coefficients
$\delta_d = \delta \gamma^d$ and any rule among tied children. Let $\eta > 0$ satisfy
$\delta \gamma^D \le \eta / 3$, and assume that every node $i$ of depth $d < D$ with $\Delta_i \le \eta$ has
$\mu_i - \mu_j \le \delta_d$ for every leaf $j$ below it. Let $J_\eta$ be the set of leaves $j$ with
$\Delta_j \le \eta$, and let $n_0$ be as for the [visit counts of BAST](visit-counts-of-bast.md): $n_0(g)$ is the least
integer $m \ge 1$ with $m > \frac{2}{g^2} \log\big(2N m(m+1)/\beta\big)$. Then with probability at least $1 - \beta$,
for every $n \ge 1$,

$$
\bar R_n \le \sum_{i \in J_\eta,\ \Delta_i > 0} \Delta_i\, n_0(\Delta_i) + 2 \Big(\frac{3\delta}{\eta}\Big)^c n_0(\eta/3).
$$

## Depends on

- [BAST, the bandit algorithm for smooth trees](bast.md)
- [Bandit tree search on a binary tree](bandit-tree-search.md)
- [Visit counts of BAST](visit-counts-of-bast.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)

## Proof depends on

- [Visit counts of BAST](visit-counts-of-bast.md)

Let $h$ be the least depth with $\delta \gamma^h \le \eta/3$. The source splits the rounds by the node of depth $h$
that their trajectory passes through. If that node has gap at most $2\eta/3$, the assumption puts every leaf below it
within $\eta$ of $\mu^*$, so the round ends in $J_\eta$, and those rounds cost at most the first sum. A node of depth
$h$ with a larger gap is visited at most $n_0(\eta/3)$ times by the visit counts, as a node of their set $I$ if
$h < D$ and as a leaf if $h = D$; there are
$2^h \le 2 (3\delta/\eta)^c$ nodes of depth $h$, and each of these rounds costs at most $1$ (Section 5, the proof of
Theorem 4, p. 7).

## Remarks

The source's claims beyond the statement above. Coquelin and Munos state Theorem 4 in closed form, with
$\frac{6}{\Delta_i} \log\frac{4N}{\Delta_i^2 \beta}$ for each leaf of $J_\eta$ and
$\frac{54 (3\delta)^c}{\eta^{2+c}} \log\frac{4N}{\eta^2 \beta}$ for the second term (Theorem 4, p. 7). No source settles this
claim; the source's proof gives the weaker form recorded under Sources. They note that the bound has no explicit
exponential dependence on $D$, though the factor $1/\Delta$ of its second form, $\Delta$ the smallest gap, can be of
order $1/\gamma^D$ under the smoothness assumption, and that it improves on Flat UCB when few leaves are within $\eta$
of the optimum (p. 7).

## Sources

- P.-A. Coquelin and R. Munos, "Bandit algorithms for tree search", in *Proceedings of the 23rd Conference on Uncertainty in Artificial Intelligence (UAI 2007)*, Vancouver, 2007; the version read is the HAL deposit, cited by the pages of its PDF file, whose first page is HAL's cover, <https://inria.hal.science/inria-00150207v1>: Section 5, Assumption $A_\eta$ (p. 6), and Theorem 4 and its proof (p. 7).
  - **The depth $h$.** The source's proof takes the nodes of depth $h$, the least depth with $\delta \gamma^h \le \eta/3$, which are nodes of the tree only when $h \le D$; the page assumes $\delta \gamma^D \le \eta/3$, which the proof uses.
  - **The counts.** The page states the bound with the counts that the proof of the visit counts establishes, before their closed forms. The closed form of the second term that the proof gives from them is $\frac{108 (3\delta)^c}{\eta^{2+c}} \log\frac{36N}{\eta^2 \beta}$, weaker than the printed one: the printed bound drops the factor $2$ of $2^h \le 2(3\delta/\eta)^c$, and the factor $9$ from $(\Delta_i - \delta_h)^2 \ge \eta^2/9$ inside the logarithm.
  - **Ties.** The proof uses only that each chosen child has a largest bound, so the bound holds for every rule among tied children.
