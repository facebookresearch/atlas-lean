# Convergence with exponentially bounded boundary values

Let $(E,c,B,b)$ be a [boundary-value problem](kernel-boundary-value-problem.md) in $d\ge1$ variables whose shift set has convex hull disjoint from the closed nonpositive orthant of $\mathbb R^d$, and let $(a_{\boldsymbol r})$ be its [unique solution](kernel-recurrence-unique-solution.md), with interior series $F_Z$, known series $K$ and unknown series $U$. Write $c_{\boldsymbol s}$ for the coefficient of shift $\boldsymbol s$ and $b_{\boldsymbol r}$ for the boundary value at $\boldsymbol r\in B$.

Suppose there are a vector $\boldsymbol v\in\mathbb Z_{>0}^d$ and a real number $\gamma\ge 0$ such that $\boldsymbol v\cdot\boldsymbol s\ge 1$ for each $\boldsymbol s\in E$ and

$$0<\sum_{\boldsymbol s\in E}|c_{\boldsymbol s}|\le e^\gamma,\qquad |b_{\boldsymbol r}|\le e^{\gamma\boldsymbol v\cdot\boldsymbol r}\quad(\boldsymbol r\in B).$$

If $K$ converges absolutely on some neighbourhood of the origin in $\mathbb C^d$, then so do $F_Z$ and $U$.

## Depends on

- [Boundary-value problem for a constant-coefficient recurrence](kernel-boundary-value-problem.md)
- [Unique solvability of a recurrence with a separated shift set](kernel-recurrence-unique-solution.md)

## Proof depends on

- [Kernel equation for a boundary-value problem](kernel-equation-for-boundary-problems.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §2.3, Lemma 2.16, printed pp. 51–52. The printed lemma states local analyticity of $F_Z$ and $U$ when $K$ is analytic, for a finite separated shift set in $\mathbb N^d$. The version stated here for separated shifts in $\mathbb Z^d$ under the explicit exponential boundary and coefficient bounds is derived here from the induction on p. 52. The boundary bound is a hypothesis here, not a consequence attributed to analyticity of $K$. [Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf)
