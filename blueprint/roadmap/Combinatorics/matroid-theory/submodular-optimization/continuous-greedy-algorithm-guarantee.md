# Continuous greedy algorithm for monotone submodular maximization

Integrating the linear-optimization gradient flow $\frac{dy}{dt} = \arg\max_{v \in P} v^\top \nabla F(y)$ over $t \in [0, 1]$ inside any solvable down-monotone polytope $P \subseteq [0, 1]^E$ produces a fractional point $y(1) \in P$ whose multilinear extension value is at least $(1 - 1/e)$ times $\max_{y \in P} F(y)$.

Let $E$ be a finite set of size $n \ge 1$, let $f : 2^E \to \mathbb{R}_{\ge 0}$ be a nonnegative monotone submodular function with multilinear extension $F : [0, 1]^E \to \mathbb{R}_{\ge 0}$, and let $P \subseteq [0, 1]^E$ be a nonempty down-monotone (solvable) polytope ($0 \in P$ and $0 \le y \le x \in P \implies y \in P$), in particular a matroid independence polytope $P(M)$. Let $\mathrm{OPT} = \max \{ f(S) : S \subseteq E,\; \chi^S \in P \}$.

1. (**Exact continuous greedy process**) Let $y : [0, 1] \to P$ satisfy $y(0) = 0$ and the differential inclusion

$$
\frac{dy}{dt} = v(y(t)), \qquad v(y) \in \arg\max_{v \in P} v^\top \nabla F(y).
$$

Then $y(1) = \int_0^1 v(y(t))\, dt \in P$ (by convexity of $P$) and

$$
F(y(1)) \ge \Bigl(1 - \frac{1}{e}\Bigr) \max_{y \in P} F(y).
$$

2. (**Polynomial-time discretized implementation**) Assume in addition that every element $e \in E$ satisfies $\chi^{\{e\}} \in P$ (so $\max_{e \in E} f(\{e\}) \le \mathrm{OPT}$; for a matroid $M$, achieved by discarding loops). Discretizing time into $T = O(n^2 / \varepsilon)$ steps and estimating $\nabla F(y)$ via $O((n^2 / \varepsilon^2) \log(n/\varepsilon))$ independent random samples per step computes, in polynomial time with high probability given a linear optimization oracle for $P$ and a value oracle for $f$, a point $y \in P$ satisfying $F(y) \ge (1 - 1/e - \varepsilon)\mathrm{OPT}$.

## Proof idea

Let $O \subseteq E$ achieve $\mathrm{OPT}$ with $\chi^O \in P$. For any $y \in [0, 1]^E$, define $d = (y \vee \chi^O) - y \ge 0$, where $(y \vee \chi^O)_e = \max(y_e, \chi^O_e)$. Monotonicity of $F$ gives $F(y \vee \chi^O) \ge F(\chi^O) = \mathrm{OPT}$, while concavity of $F$ along the nonnegative direction $d \ge 0$ and $d \le \chi^O$ with $\nabla F(y) \ge 0$ yield

$$
\mathrm{OPT} - F(y) \le F(y + d) - F(y) \le d^\top \nabla F(y) \le (\chi^O)^\top \nabla F(y) \le v(y)^\top \nabla F(y) = \frac{d}{dt} F(y(t)).
$$

Integrating the differential inequality $\frac{d}{dt}(\mathrm{OPT} - F(y(t))) \le -(\mathrm{OPT} - F(y(t)))$ from $t = 0$ to $t = 1$ with $F(y(0)) = f(\emptyset) \ge 0$ yields $\mathrm{OPT} - F(y(1)) \le e^{-1} \mathrm{OPT}$, hence $F(y(1)) \ge (1 - 1/e)\mathrm{OPT}$. In the discretized version, step-size second-order error is bounded by $O(\delta^2 n^2 \mathrm{OPT})$ using submodularity, and concentration bounds control sampling error.

## Depends on

- [Multilinear extension of a submodular function](multilinear-extension-of-submodular-function.md)
- [Matroid independence polytope](../matroid-polytopes-and-polymatroids/matroid-independence-polytope.md)
- [Matroid polytope points obey rank inequalities](../matroid-polytopes-and-polymatroids/matroid-polytope-points-obey-rank-inequalities.md)
- [Matroid base polytope and the rank hyperplane](../matroid-polytopes-and-polymatroids/matroid-base-polytope-and-the-rank-hyperplane.md)

## Proof depends on

- [Monotonicity and directional concavity of the multilinear extension](multilinear-extension-monotonicity-and-directional-concavity.md)

## Sources

- G. Calinescu, C. Chekuri, M. Pál, and J. Vondrák, "Maximizing a monotone submodular function subject to a matroid constraint", *SIAM Journal on Computing* 40(6) (2011), 1740–1766 (§3.1–3.2), <https://doi.org/10.1137/080733991>
- J. Vondrák, "Optimal approximation for the submodular welfare problem in the value oracle model", *Proceedings of the 40th Annual ACM Symposium on Theory of Computing (STOC)*, 2008, 67–74, <https://doi.org/10.1145/1374376.1374389>
