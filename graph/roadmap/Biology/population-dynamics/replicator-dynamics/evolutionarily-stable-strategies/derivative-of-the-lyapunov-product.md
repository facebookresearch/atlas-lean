# Derivative of the Lyapunov product along replicator solutions

**Lemma (Hofbauer, Schuster and Sigmund, p. 611, derivative calculation before D4).** Let $n$ be a positive integer, $S_n$ the simplex of vectors in $\mathbb R^n$ with nonnegative coordinates summing to $1$, and $A\in\mathbb R^{n\times n}$ a payoff matrix. Fix $p\in S_n$ and let $P_p(y)=\prod_{i:\,p_i>0}y_i^{p_i}$ for $y\in S_n$. If $x(t)$ is a solution in $S_n$ of the replicator equation $\dot x_i=x_i((Ax)_i-x^{\mathsf T}Ax)$, then at each interior time of its interval of definition,

$$
\frac{d}{dt}P_p(x(t))=P_p(x(t))\bigl(p^{\mathsf T}Ax(t)-x(t)^{\mathsf T}Ax(t)\bigr).
$$

## Depends on

- [Lyapunov product for a simplex state](lyapunov-product-for-a-simplex-state.md)
- [Solution of the replicator equation](../is-solution.md)

## Proof depends on

- [Invariance of the faces of the simplex](../eq-zero-of-eq-zero.md)

## Sources

- J. Hofbauer, P. Schuster and K. Sigmund, A note on evolutionary stable strategies and game dynamics, J. Theor. Biol. 81 (1979), 609–612, p. 611, derivative calculation before D4. <https://doi.org/10.1016/0022-5193(79)90058-4>
