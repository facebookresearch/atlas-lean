# Regret of HOO

Let $(P_{h,i})$ be a [tree of coverings](trees-of-coverings/tree-of-coverings.md) of a measurable space $\mathcal X$, $\nu_1 > 0$ and
$0 < \rho < 1$, and let $\ell$ be a [dissimilarity](dissimilarity.md) on $\mathcal X$ such that the regions
[shrink geometrically](geometrically-shrinking-regions.md) with constants $\nu_1$, $\rho$ and some $\nu_2 > 0$. Let
$\nu$ be a Markov kernel from $\mathcal X$ to $[0, 1]$ whose mean-payoff function $f$ is
[weakly Lipschitz](weakly-lipschitz-function.md) with respect to $\ell$, and let $d$ be the
[$4\nu_1/\nu_2$-near-optimality dimension](near-optimality-dimension-through-packing-numbers.md) of $f$ with respect to
$\ell$, which is defined, as under these hypotheses the packing numbers it uses are defined (see the proof). Then for
every real $d' > d$ there is a constant $\gamma$ such that every run of
[HOO](hierarchical-optimistic-optimization/hoo.md) with parameters $\nu_1$ and $\rho$ satisfies, for every $n \ge 2$,

$$
\mathbb E[R_n] \le \gamma \, n^{(d'+1)/(d'+2)} (\log n)^{1/(d'+2)},
$$

where $R_n$ is the [cumulative pseudo-regret](cumulative-pseudo-regret.md) and the powers are real powers. The constant
$\gamma$ depends on $d'$, on the parameters $\nu_1$, $\rho$, $\nu_2$, $\ell$ and the tree, and on $\nu$; it does not
depend on $n$, on the tie-breaking rule or on the choice of the points. If $d = \infty$ there is no such $d'$.

## Remarks

*The source.* Bubeck, Munos, Stoltz and Szepesvári state: "Consider HOO tuned with parameters such that Assumptions A1
and A2 hold for some dissimilarity $\ell$. Let $d$ be the $4\nu_1/\nu_2$–near-optimality dimension of the mean-payoff
function $f$ w.r.t. $\ell$. Then, for all $d' > d$, there exists a constant $\gamma$ such that for all $n \ge 1$,
$\mathbb E\big[R_n\big] \le \gamma n^{(d'+1)/(d'+2)} \big(\ln n\big)^{1/(d'+2)}$" (Theorem 6, Section 4.2,
p. 1670), with their Assumptions A1 and A2 of Section 4.1 (pp. 1665–1666).

*A modified statement.* The statement is modified for $n = 1$: there the source's right side is $0$, while
$\mathbb E[R_1] = f^* - \mathbb E[f(X_1)]$ can be positive, so the bound is stated for $n \ge 2$.

*The runs.* The runs are the source's run, with random tie-breaking, which is the
[run of HOO with random tie-breaking](coin-run.md) with these parameters, any point kernels and the noisy evaluations
given by the Markov kernel, and every run with tie-breaking rules given for each round: the interaction of these noisy
evaluations with a strategy whose kernels are those of HOO with these parameters, any tie-breaking rules and any point
kernels. The constant $\gamma$ is chosen before the tie-breaking rules, the point kernels, the strategy and $n$, and the
same $\gamma$ bounds both kinds of runs; $\log$ is the natural logarithm. The space is nonempty, as its regions are.

## Proof

For $h \ge 0$ let $\Delta_{h,i} = f^* - \sup_{P_{h,i}} f$, let $I_h$ be the set of nodes $(h, i)$ with
$\Delta_{h,i} \le 2\nu_1\rho^h$, and, for $h \ge 1$, let $J_h$ be the set of nodes of depth $h$ not in $I_h$ whose
parent is in $I_{h-1}$; so $\lvert J_h \rvert \le 2\lvert I_{h-1} \rvert$, as $J_h$ lies in the union over the nodes of
$I_{h-1}$ of their two children (the cardinality of a union of two finite sets, by induction on $I_{h-1}$). Steps 1 to 3
bound the regret of a run with tie-breaking rules given for each round, with a constant $\gamma$ that does not depend on
these rules, on the point kernels or on $n$; step 4 gives the run with random tie-breaking.

1. *Size of $I_h$.* By the bound on [regions of small suboptimality](regions-of-small-suboptimality.md) with $c = 2$,
   $P_{h,i} \subseteq \mathcal X_{4\nu_1\rho^h}$ for $(h, i) \in I_h$, and the balls $B_{h,i}$ of these nodes are
   pairwise disjoint and contained in their regions, so
   $\lvert I_h \rvert \le N(\mathcal X_{4\nu_1\rho^h}, \ell, \nu_2\rho^h)$. Here every packing number
   $N(S, \ell, \varepsilon)$, $S \subseteq \mathcal X$, $\varepsilon > 0$, is defined: if $\nu_1\rho^g < \varepsilon$,
   two centers of disjoint balls of radius $\varepsilon$ cannot lie in one region of depth $g$ (the second would lie in
   the ball of the first), so there are at most $2^g$ of them. By the definition of $d$, as $d' > d$, there is
   $\varepsilon_{d'} \in (0, 1)$ with
   $N(\mathcal X_{(4\nu_1/\nu_2)\varepsilon}, \ell, \varepsilon) \le \varepsilon^{-d'}$ for
   $0 < \varepsilon \le \varepsilon_{d'}$. So there is $C \ge 1$ with
   $N(\mathcal X_{(4\nu_1/\nu_2)\varepsilon}, \ell, \varepsilon) \le C\varepsilon^{-d'}$ for
   $0 < \varepsilon \le \nu_2$: for $\varepsilon \le \varepsilon_{d'}$ by the choice of $\varepsilon_{d'}$; for
   $\varepsilon_{d'} < \varepsilon \le \nu_2$ the count is at most $N(\mathcal X, \ell, \varepsilon_{d'})$. Hence
   $\lvert I_h \rvert \le C(\nu_2\rho^h)^{-d'}$ for every $h \ge 0$, with
   $C = \max\{1, N(\mathcal X, \ell, \varepsilon_{d'}) \nu_2^{d'}\}$.
2. *Splitting the regret.* Let $H \ge 1$. Almost surely, the point of each round lies in the region of the node played
   at that round. Every node is a descendant of a node of $I_H$, belongs to $I_h$ for some $h < H$, or is a descendant
   of a node of $J_h$ for some $1 \le h \le H$ (take the first ancestor outside the sets $I$); this is used as a
   covering only, each round being charged through that ancestor. Each node is played at most once. Points played below
   a node of $I_H$ cost at most $4\nu_1\rho^H$ each, points played at a node of $I_h$ cost at most $4\nu_1\rho^h$, and
   points played below a node of $J_h$ cost at most $4\nu_1\rho^{h-1}$, as its parent is in $I_{h-1}$. A node of $J_h$
   has $\Delta_{h,i} > 2\nu_1\rho^h$, so the bound on
   [plays below a suboptimal node by HOO with given tie-breaking rules](../../integral-count-le.md) gives
   $\mathbb E[T_{h,i}(n)] \le 8\log n/(\nu_1\rho^h)^2 + 4$. Hence

    $$
    \mathbb E[R_n] \le 4\nu_1\rho^H n + \sum_{h=0}^{H-1} 4\nu_1\rho^h \lvert I_h \rvert
      + \sum_{h=1}^{H} 4\nu_1\rho^{h-1} \cdot 2\lvert I_{h-1} \rvert
        \Big(\frac{8\log n}{\nu_1^2\rho^{2h}} + 4\Big).
    $$

3. *Choice of $H$.* With step 1 and $\rho^{h(1-d')} \le \rho^{-h(1+d')}$, the last two sums are at most
   $A \rho^{-H(1+d')}(1 + \log n)$, with $C$ from step 1 and
   $A = (36\nu_1 + 64/(\nu_1\rho^2))\, C\nu_2^{-d'} / (\rho^{-(1+d')} - 1)$, by summing geometric series of ratio
   $\rho^{-(1+d')} > 1$, and $1 + \log n \le (1 + 1/\log 2)\log n$ for $n \ge 2$; the sums over $h$ are bounded
   termwise, the constants factored out of them, and the closed form of a geometric sum bounds the geometric sums.
   Take $H \ge 1$ the smallest integer with $\rho^H \le (\log n / n)^{1/(d'+2)}$, which is less than $1$. Then
   $n\rho^H \le n^{(d'+1)/(d'+2)}(\log n)^{1/(d'+2)}$ and $\rho^{H-1} > (\log n/n)^{1/(d'+2)}$, so
   $\rho^{-H(1+d')}\log n \le \rho^{-(1+d')} n^{(d'+1)/(d'+2)} (\log n)^{1/(d'+2)}$. So
   $\mathbb E[R_n] \le \gamma\, n^{(d'+1)/(d'+2)} (\log n)^{1/(d'+2)}$ with
   $\gamma = 4\nu_1 + A(1 + 1/\log 2)\rho^{-(1+d')}$, which depends neither on $n$ nor on the tie-breaking rules or the
   point kernels.
4. *Random tie-breaking.* Given its coins, the [run with random tie-breaking](coin-run.md) is the run with the
   tie-breaking rules that the coins give. Its pseudo-regret is bounded by $n$, and averaging over the coins the bound
   of step 3, whose constant does not depend on these rules, gives the same bound for it.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12
  (2011), 1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 4.1, Assumptions A1 and A2
  (pp. 1665–1666), Section 4.2, Theorem 6 (p. 1670), and Appendix A.1, its proof (pp. 1682–1684), which the proof above
  follows; the argument that the packing numbers are defined and step 4 are added.
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 3.4.2, Theorem 3.9, which states the corresponding loss bound, for the
  point returned by (3.13) and with the monograph's $\nu/3$-near-optimality dimension.
