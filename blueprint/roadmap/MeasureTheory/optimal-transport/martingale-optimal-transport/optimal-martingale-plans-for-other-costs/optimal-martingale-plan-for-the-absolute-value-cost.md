# The optimal martingale plan for the absolute-value cost

Let $\mu \preceq_C \nu$ be probability measures with finite first moment and let $\mu$ have no atoms. For the cost $c(x, y) = |y - x|$ there is exactly one optimal martingale transport plan $\pi_{abs}$. It decomposes as $\pi_{abs} = \pi_{stay} + \pi_{go}$, where $\pi_{stay}$ is the image of $\mu \wedge \nu$ under $x \mapsto (x, x)$ and $\pi_{go}$ is concentrated on the union of the graphs of two functions; in particular $\pi_{abs}$ is concentrated on a set $\Gamma$ with $|\Gamma_x| \le 3$ for every $x$.

## Depends on

- [The martingale optimal transport problem and competitors](../left-curtain-martingale-coupling/martingale-optimal-transport-problem-and-competitors.md)

## Proof depends on

- [Existence of optimal martingale transport plans](../left-curtain-martingale-coupling/existence-of-optimal-martingale-transport-plans.md)
- [The variational lemma for martingale optimal transport](../left-curtain-martingale-coupling/variational-lemma-for-martingale-optimal-transport.md)
- [Comparison of rerouted absolute-value costs](comparison-of-rerouted-absolute-value-costs.md)
- [Two-sided accumulation of fibers of uncountably many sizes](../left-curtain-martingale-coupling/two-sided-accumulation-of-fibers.md)
- [Borel sets with fibers of at most two points are two graphs](../uniqueness-and-structure-of-the-left-curtain-coupling/borel-sets-with-two-point-fibers-are-two-graphs.md)
- [Convex sets of martingale plans on two-point fibers are singletons](../uniqueness-and-structure-of-the-left-curtain-coupling/martingale-plans-on-two-point-fibers.md)

## Proof

The cost $|y - x| \ge 0$ is continuous, so an optimal plan exists by the existence theorem. Let $\pi$ be optimal with finite cost and $\Gamma$ a set given by the variational lemma. With the competitors of the proof for the Hobson–Neuberger cost, $\alpha'$ is strictly cheaper whenever $A > B$ in the comparison lemma, so for $(x, y^\pm), (x', y') \in \Gamma$ with $y^- < y' < y^+$ and $x \in\, ]y^-, y^+[$ it forbids

$$x' < x \le y', \qquad y' \le x < x', \qquad x' \notin [y^-, y^+]. \tag{24}$$

In particular $x' \ne x = y'$ is forbidden.

*The diagonal part.* Let $\pi_0 = \pi|_\Delta$ for the diagonal $\Delta$, $\bar\pi = \pi - \pi_0$, $\rho$ the common marginal of $\pi_0$, and $\bar\mu = \mu - \rho$, $\bar\nu = \nu - \rho$, $\kappa = \mu \wedge \nu - \rho \ge 0$. Then $\bar\pi$ is a martingale plan from $\bar\mu$ to $\bar\nu$ concentrated on $\bar\Gamma = \Gamma \setminus \Delta$. For $\bar\mu$-almost every $a$, $\bar\pi_a$ has barycenter $a$ and no mass at $a$, so $\bar\Gamma_a$ has points on both sides of $a$; and for $\bar\nu$-almost every $b$ some $a \ne b$ has $(a, b) \in \bar\Gamma$. Since $\kappa \le \bar\mu$ and $\kappa \le \bar\nu$, $\kappa$-almost every $x$ has $(x, y^\pm), (x', x) \in \bar\Gamma$ with $y^- < x < y^+$ and $x' \ne x$, a configuration (24) forbids. So $\kappa = 0$: $\pi_0$ is the image of $\mu \wedge \nu$ under $x \mapsto (x, x)$.

*At most two points off the diagonal.* Suppose the set $A$ of $a$ with $|\bar\Gamma_a| \ge 3$ is uncountable; after discarding a $\bar\mu$-null set, $\bar\Gamma_a$ has points on both sides of $a$ for $a \in A$. Choose three points $S_a \subseteq \bar\Gamma_a$ with one on each side of $a$ and apply the accumulation lemma to $\{(a, y) : a \in A, y \in S_a\}$: it gives $a$ and $b_1 < b_2 < b_3$ in $S_a$ with $b_1 < a < b_3$ and $b_2 \ne a$, approximated from both sides. If $a < b_2$, pick $a' < a$ close to $a$ and $b' \in \bar\Gamma_{a'}$ close to $b_2$, so that $b_1 < b' < b_3$ and $b' > a$; the triple $(a, b_1), (a, b_3), (a', b')$ has $x' = a' < x = a \le y' = b'$, which (24) forbids. If $b_2 < a$, use $a' > a$ and $b' < a$, so $y' \le x < x'$, also forbidden. So, $\mu$ having no atoms, after removing a $\mu$-null set $|\bar\Gamma_a| \le 2$ for all $a$, and $\pi$ is concentrated on $\Delta \cup \bar\Gamma$ with at most three points per fiber; by the two-graph lemma $\bar\Gamma$ is the union of two graphs.

*Uniqueness.* Every optimal plan has the same diagonal part, so the optimal plans are $\pi_0 + \bar\pi$ with $\bar\pi$ optimal from $\bar\mu = \mu - \mu \wedge \nu$ to $\bar\nu = \nu - \mu \wedge \nu$, a convex set of plans each concentrated on a set with fibers of at most two points. The lemma on two-point fibers, applied to these reduced measures after normalizing their common mass, shows that there is only one.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 7.4, Theorem 7.4 and its proof, and Remark 7.7.
