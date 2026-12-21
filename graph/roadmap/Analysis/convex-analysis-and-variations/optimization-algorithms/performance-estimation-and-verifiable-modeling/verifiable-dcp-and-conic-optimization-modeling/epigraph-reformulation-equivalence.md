# Epigraph reformulation equivalence and convexity characterization

A function $f \colon \mathbb{R}^n \to \mathbb{R} \cup \{+\infty\}$ is convex if and only if its epigraph $\operatorname{epi}(f) = \{(x, t) \in \mathbb{R}^n \times \mathbb{R} : f(x) \le t\}$ is convex, and minimizing $f_0(x)$ over $x \in C$ is exactly equivalent to minimizing the linear objective $t$ over $(x, t) \in \operatorname{epi}(f_0) \cap (C \times \mathbb{R})$.

Let $C \subseteq \mathbb{R}^n$ be a set and let $f_0 \colon \mathbb{R}^n \to \mathbb{R} \cup \{+\infty\}$ be proper. Define the **epigraph** of $f_0$ by $\operatorname{epi}(f_0) := \{(x, t) \in \mathbb{R}^n \times \mathbb{R} : f_0(x) \le t\}$.

**Convexity characterization:** $f_0$ is convex if and only if $\operatorname{epi}(f_0)$ is a convex subset of $\mathbb{R}^n \times \mathbb{R}$ (and $f_0$ is lower semicontinuous iff $\operatorname{epi}(f_0)$ is closed).

**Optimization equivalence:** Consider the original problem $(P)$: $\inf\{f_0(x) : x \in C\}$ and its **epigraph form** $(P_{\text{epi}})$:

$$
\inf_{(x, t) \in \mathbb{R}^n \times \mathbb{R}} \bigl\{\, t : (x, t) \in \operatorname{epi}(f_0),\; x \in C \,\bigr\}.
$$

Then $\operatorname{val}(P) = \operatorname{val}(P_{\text{epi}})$ in $[-\infty, +\infty]$. Specifically, every $x \in C \cap \operatorname{dom} f_0$ lifts to the feasible pair $(x, f_0(x))$ with equal objective value $f_0(x)$; conversely, every feasible $(x, t)$ of $(P_{\text{epi}})$ projects to $x \in C \cap \operatorname{dom} f_0$ with $f_0(x) \le t$. Consequently, for $x^\star \in C \cap \operatorname{dom} f_0$, $x^\star$ is optimal for $(P)$ if and only if $(x^\star, f_0(x^\star))$ is optimal for $(P_{\text{epi}})$, and every optimal $(x^\star, t^\star)$ of $(P_{\text{epi}})$ satisfies $t^\star = f_0(x^\star)$ with $x^\star$ optimal for $(P)$.

## Depends on

- [Lower semicontinuous functions have closed epigraphs](../../../optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/is-closed-epi-real.md)

## Proof depends on

- [Lower semicontinuous functions have closed epigraphs](../../../optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/is-closed-epi-real.md)

## Informally uses

- [Primal optimal value](../../../optimality-conditions-duality-and-subdifferentials/lagrange-duality/primal-value.md)

## Sources

- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, Section 3.1.7, Section 4.1.1 (optimal points are feasible, so lie in the domain of the problem) and Section 4.1.3 (eq. (4.11)), [book site](https://web.stanford.edu/~boyd/cvxbook/).
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Section 4, [doi:10.1515/9781400873173](https://doi.org/10.1515/9781400873173).
