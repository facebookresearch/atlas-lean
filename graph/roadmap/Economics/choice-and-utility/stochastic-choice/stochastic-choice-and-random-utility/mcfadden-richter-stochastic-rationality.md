# McFadden–Richter axiom of revealed stochastic preference

The axiom of revealed stochastic preference is a family of linear inequalities, reducible to finitely many, that exactly characterizes which random choice data on finitely many budgets come from a population of utility maximizers.

**Setting.** $X$ is a finite set of alternatives, $\mathcal{R}$ the set of strict linear orders on $X$, and $B_1,\dots,B_m\subseteq X$ nonempty budgets. For each $t$, $\pi_t$ is a probability on $B_t$; write $\pi_t(C)=\sum_{x\in C}\pi_t(x)$. For $\succ\in\mathcal{R}$ let $m_\succ(B)$ be the $\succ$-best element of $B$.

**Theorem (McFadden and Richter 1990).** There is a probability $\nu$ on $\mathcal{R}$ with $\pi_t(C)=\nu\{\succ: m_\succ(B_t)\in C\}$ for all $t$ and $C\subseteq B_t$ if and only if, for every finite sequence $(t_1,C_1),\dots,(t_k,C_k)$ with $C_j\subseteq B_{t_j}$ (repetitions allowed),

$$
\sum_{j=1}^{k}\pi_{t_j}(C_j)\ \le\ \max_{\succ\in\mathcal{R}}\ \sum_{j=1}^{k}\mathbf{1}\bigl[m_\succ(B_{t_j})\in C_j\bigr].
$$

**Remark.** McFadden and Richter treat general budget sets with measurable families of preferences; the finite case above carries the combinatorial core.

## Depends on

- [Random choice rule](random-choice-rule.md)

## Proof depends on

None.

## Expansion

- Encode each $\succ$ as the 0/1 vector of its choices on all budgets; rationalizability means the data vector lies in the convex hull of these finitely many vectors.
- Necessity: the left side is the $\nu$-average of the integer sums on the right.
- Sufficiency: if the data lie outside the hull, a separating hyperplane with rational weights exists because the hull is a rational polytope.
- Multiply the inequality by a common denominator to make the weights integers. Since each $\pi_t$ sums to one, adding a constant to the weights of one budget shifts both sides equally; adding a suitable integer for each budget makes the weights nonnegative integers, i.e. a sequence with repetitions violating the axiom.

## Sources

- [Revealed stochastic preference: a synthesis](https://doi.org/10.1007/s00199-004-0495-3) — McFadden, D. L. (2005), Economic Theory 26, 245–264.
- McFadden, D. and Richter, M. K. (1990), Stochastic rationality and revealed stochastic preference, in Chipman, McFadden and Richter (eds.), Preferences, Uncertainty, and Optimality, Westview Press. Related record: [Revealed stochastic preference: a synthesis (Studies in Economic Theory, pp. 1–20)](https://doi.org/10.1007/3-540-29578-x_1).
