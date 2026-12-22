# Aumann–Shapley value for non-atomic games

There is a unique value $\varphi$ on the space $pNA$. It maps $pNA$ into $NA$ and satisfies $\lVert\varphi v\rVert\le\lVert v\rVert$ for every $v\in pNA$.

Moreover, let $\mu=(\mu_1,\dots,\mu_k)$ be a vector of measures in $NA^1$ and let $f$ be a real function that is continuously differentiable on a neighborhood of the range of $\mu$ in $\mathbb{R}^k$ with $f(0)=0$. Then the game $v=f\circ\mu$ belongs to $pNA$, and its value is given by the **diagonal formula**

$$
(\varphi v)(S)=\int_0^1\sum_{j=1}^k\frac{\partial f}{\partial y_j}(t,\dots,t)\,\mu_j(S)\,dt\qquad\text{for } S\in\mathcal{C}.
$$

Each player is thus credited with its marginal contribution to coalitions drawn along the diagonal, where every coalition is a uniform sample of a fraction $t$ of the population.

## Depends on

- [Non-atomic games and the space pNA](non-atomic-game-space-pna.md)
- [Lyapunov convexity theorem](../../../MeasureTheory/measures/lyapunov-convexity-theorem/lyapunov-convexity.md)

## Expansion

A proof must show that symmetry, linearity, positivity and efficiency determine the value of every polynomial in non-atomic probability measures, by reducing a polynomial to a function of a vector measure and using automorphisms that permute the measures' ranges to force the diagonal formula; that the value so defined on polynomials is bounded in the variation norm, hence extends uniquely by continuity to $pNA$; that the extension takes values in $NA$; and that composites $f\circ\mu$ with $f$ continuously differentiable lie in $pNA$ and satisfy the diagonal formula by approximating $f$ by polynomials in the appropriate norm.

## Sources

- Robert J. Aumann and Lloyd S. Shapley, *Values of Non-Atomic Games*, Princeton University Press, 1974 (reprint 2015), [doi:10.1515/9781400867080](https://doi.org/10.1515/9781400867080).
