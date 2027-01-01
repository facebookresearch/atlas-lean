# Epigraph reformulation equivalence and convexity characterization

Let $n$ be a nonnegative integer and $C \subseteq \mathbb{R}^n$ any set, possibly empty.
Let $f_0 \colon \mathbb{R}^n \to \mathbb{R} \cup \{+\infty\}$ be proper, meaning that its domain
$\operatorname{dom} f_0 = \{x : f_0(x) < +\infty\}$ is nonempty. Its **epigraph** is

$$
\operatorname{epi}(f_0) = \{(x,t) \in \mathbb{R}^n \times \mathbb{R} : f_0(x) \le t\}.
$$

**Convexity characterization:** $f_0$ is convex if and only if $\operatorname{epi}(f_0)$ is convex,
and $f_0$ is lower semicontinuous if and only if $\operatorname{epi}(f_0)$ is closed.
Here convexity of $f_0$ means that for all $x,y \in \mathbb{R}^n$ and $0 < \theta < 1$,

$$
f_0(\theta x + (1-\theta)y) \le \theta f_0(x) + (1-\theta) f_0(y),
$$

where a positive multiple of $+\infty$ is $+\infty$.

**Optimization equivalence:** Compare minimizing $f_0$ over $C$ with minimizing the linear
objective $t$ over the feasible pairs $(x,t) \in \operatorname{epi}(f_0)$ with $x \in C$.
Their values agree in $[-\infty,+\infty]$, with $\inf \emptyset = +\infty$:

$$
\inf_{x \in C} f_0(x) = \inf_{(x,t) \in \operatorname{epi}(f_0),\, x \in C} t.
$$

No convexity or lower semicontinuity is required for this equivalence, and $C$ need not meet
$\operatorname{dom} f_0$.

- Each $x \in C \cap \operatorname{dom} f_0$ lifts to a feasible pair $(x,f_0(x))$ with the same
  objective value. Conversely, every feasible $(x,t)$ projects to $x \in C \cap \operatorname{dom} f_0$
  with $f_0(x) \le t$.
- For $x^\star \in C \cap \operatorname{dom} f_0$, $x^\star$ minimizes $f_0$ over $C$ if and only if
  $(x^\star,f_0(x^\star))$ minimizes $t$ over the feasible pairs.
- Every optimal feasible pair $(x^\star,t^\star)$ satisfies $t^\star = f_0(x^\star)$, and $x^\star$
  minimizes $f_0$ over $C$.

## Informally uses

- [Primal optimal value](../../../optimality-conditions-duality-and-subdifferentials/lagrange-duality/primal-value.md)

## Sources

- S. Boyd and L. Vandenberghe, [*Convex Optimization*](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf), Cambridge University Press, 2004, §§3.1.1–3.1.2 and 3.1.7 (pp. 67–68, 75), §4.1.1 (pp. 127–128), §4.1.3 (eq. (4.11), p. 134) and Appendix A.3.3 (pp. 639–640). The book uses closed sublevel sets and problems given by constraint functions. The lower semicontinuity formulation and the equivalence for arbitrary $C$, including the equality of infima and the lift and projection, are derived here.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Section 4 (not read; unverified).
