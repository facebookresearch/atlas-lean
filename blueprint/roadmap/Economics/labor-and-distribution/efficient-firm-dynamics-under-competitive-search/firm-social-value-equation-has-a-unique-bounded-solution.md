
# The firm social-value equation has exactly one bounded solution

In the [firm social-value equation](firm-social-value-equation.md) of the [planning problem with firm dynamics and search frictions](planning-problem-with-firm-dynamics-and-search-frictions.md), assume in addition that recruitment costs are nonnegative and vanish without vacancies: $C(V, L, y) \ge 0$ for all $V \ge 0$, $L \in [0, \bar L]$ and $y \in Y = \{x z_i : x \in X,\ 1 \le i \le n\}$, and $C(0, L, y) = 0$ for all $L \in [0, \bar L]$ and $y \in Y$. Then for every $M \in [0, \infty)^n$ and every $\bar L > 0$:

1. $T_M$ maps bounded functions on $S$ to bounded functions on $S$, and it is a [contracting map](../../../Analysis/fixed-point-theory/banach-contraction-principle/contracting-with.md) with constant $\beta$ for the sup norm $\lVert G \rVert = \sup_{S} |G|$;
2. the equation $G = T_M G$ has exactly one bounded solution $G_M$;
3. for every bounded $G_0 \colon S \to \mathbb R$, the iterates $T_M^{k} G_0$ converge to $G_M$ uniformly on $S$ as $k \to \infty$.

## Depends on

- [Firm social-value equation](firm-social-value-equation.md)
- [Planning problem with firm dynamics and search frictions](planning-problem-with-firm-dynamics-and-search-frictions.md)
- [Contracting map](../../../Analysis/fixed-point-theory/banach-contraction-principle/contracting-with.md)

## Proof depends on

- [Blackwell's sufficient conditions for a contraction](../../../Analysis/fixed-point-theory/banach-contraction-principle/blackwell-sufficient-conditions.md): view $S$ as a subset of $\mathbb R^3$ through $(L, x, i)$. *Boundedness.* Since $F$ is increasing, $|F(L)| \le A = \max(|F(0)|, |F(\bar L)|)$ on $[0, \bar L]$; put $B_1 = A \max_{y \in Y} |y|$. Because $b, f, \mu_i, \lambda(m), V$ and $C$ are nonnegative, every term inside the supremum is at most $B_1 + \beta \lVert G \rVert$, using that the transition probabilities sum to $1$ and $0 \le 1 - \delta \le 1$. The choice $\delta = 1$, $s = 1$, $V = 0$, $m = 0$ is feasible (next-period employment is $0$) and, by $C(0, L, y) = 0$, its value is at least $-B_1 - b \bar L - f - \mu_i \bar L$. So $T_M G$ is bounded. *Monotonicity.* If $G \le G'$ pointwise, every term inside the supremum for $G'$ is at least the corresponding term for $G$, because $\beta (1 - \delta) \ge 0$ and the transition probabilities are nonnegative; hence $T_M G \le T_M G'$. *Discounting.* For a constant $a \ge 0$, replacing $G$ by $G + a$ adds $\beta (1 - \delta) a \le \beta a$ to every term, since the probabilities sum to $1$; hence $T_M(G + a) \le T_M G + \beta a$. Blackwell's conditions then make $T_M$ contracting with constant $\beta$.
- [Banach's fixed-point theorem: existence](../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md), [uniqueness](../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-unique.md) and [convergence of the iterates](../../../Analysis/fixed-point-theory/banach-contraction-principle/tendsto-iterate-fixed-point.md), applied to $T_M$ on the space $B(S)$ of bounded functions with the sup metric. $B(S)$ is nonempty (it contains $0$), and it is complete by an argument given here: a Cauchy sequence $(G_k)$ in $B(S)$ is Cauchy at each point, so it has a pointwise limit $G$ by completeness of $\mathbb R$; letting $l \to \infty$ in $|G_k(p) - G_l(p)| \le \varepsilon$ for $k, l \ge k_0$ gives $\sup_S |G_k - G| \le \varepsilon$ for $k \ge k_0$, so $G$ is bounded and $G_k \to G$ in the sup metric. Convergence in the sup metric is uniform convergence on $S$.

## Sources
- L. Kaas and P. Kircher, "Efficient firm dynamics in a frictional labor market", *American Economic Review* 105(10):3030–3060, 2015, <https://doi.org/10.1257/aer.20131702> (version read: the authors' peer-reviewed accepted manuscript in the University of Edinburgh repository, <https://www.pure.ed.ac.uk/ws/files/19360210/Efficient_Firm_Dynamics.pdf>): proof of Proposition 4(b) in Appendix A ("for any given vector $M \in \mathbb R^n_+$, the system of recursive equations (14) has a unique solution", by the contraction mapping theorem) and proof of Lemma A.4(a) (the operator on bounded functions on $[0, \bar L]$ satisfies Blackwell's sufficient conditions). The source does not state the conditions on $C$ used here for boundedness; the page adds them as hypotheses.
