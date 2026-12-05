# Approximate rank and the log-approximate-rank conjecture

For finite index sets $X$ and $Y$, a real matrix $F \in \mathbb{R}^{X \times Y}$ and a real tolerance $\varepsilon$, the **$\varepsilon$-approximate rank** of $F$ is

$$
\operatorname{rank}_{\varepsilon}(F) = \min\bigl\{ \operatorname{rank}(M) : M \in \mathbb{R}^{X \times Y},\ |M(x,y) - F(x,y)| \le \varepsilon \ \forall x, y \bigr\},
$$

and $0$ when no real matrix is within $\varepsilon$ of $F$ in every entry, as for $\varepsilon < 0$.

For a sign matrix $F = (-1)^{f}$, its logarithm bounds communication cost from below: a private-coin protocol of cost $c$ with error at most $\varepsilon < 1/2$ at every input pair gives $\operatorname{rank}_{2\varepsilon}(F) \le 2^{c}$, and for public coins the same logarithmic bound holds up to Newman's overhead: [approximate rank lower bounds](approx-rank-of-private-coins.md).

## Remarks

Lee and Shraibman (Definition 4.1) define approximate rank multiplicatively: for a sign matrix $A$ and $\alpha \ge 1$, $\operatorname{rank}^{\alpha}(A) = \min\{\operatorname{rank}(B) : 1 \le A_{ij} B_{ij} \le \alpha \text{ for all } i, j\}$. For a sign matrix and an additive tolerance $0 \le t < 1$, dividing an approximant by $1 - t$ turns the additive condition into this one with $\alpha = (1+t)/(1-t)$, without changing rank.

The **log-approximate-rank conjecture** (Lee–Shraibman, Conjecture 4.1) asserted that randomized communication complexity is bounded above by a polynomial in the logarithm of approximate rank; [Chattopadhyay, Mande and Sherif refuted it](cms-log-approx-rank.md).

## Sources

- T. Lee, A. Shraibman, "Lower bounds in communication complexity", Foundations and Trends in Theoretical Computer Science 3 (2009), Definition 4.1 and Conjecture 4.1.
- A. Chattopadhyay, N. S. Mande, S. Sherif, "The log-approximate-rank conjecture is false", STOC (2019); Journal of the ACM 67 (2020).
