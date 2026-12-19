# Yaari dual theory representation

Yaari's dual theory swaps the roles of payments and probabilities: imposing independence on mixtures of quantile functions yields a value that is linear in payments and nonlinear in decumulative probabilities.

**Setting.** Let $\mathcal{D}$ be the set of distribution functions of random variables with values in $[0,1]$, and $\succsim$ a preference on $\mathcal{D}$. For $F \in \mathcal{D}$ let $F^{-1}(s) = \inf\{t : F(t) \ge s\}$ for $s \in (0,1]$. The *dual independence* axiom requires that $F \succsim G$ implies $H_F \succsim H_G$ for all $\alpha \in [0,1]$ and $H \in \mathcal{D}$, where $H_F$ is the distribution whose quantile function is $\alpha F^{-1} + (1-\alpha) H^{-1}$, and $H_G$ is defined likewise from $G$.

**Theorem (Yaari 1987).** If $\succsim$ is a complete preorder that is continuous with respect to the $L^1$ distance between distribution functions, monotone with respect to first-order stochastic dominance, strictly prefers the sure prize $1$ to the sure prize $0$, and satisfies dual independence, then there is a unique continuous nondecreasing $f \colon [0,1] \to [0,1]$ with $f(0) = 0$ and $f(1) = 1$ such that

$$
F \succsim G \iff \int_0^1 f\bigl(1 - F(t)\bigr)\,dt \ge \int_0^1 f\bigl(1 - G(t)\bigr)\,dt.
$$

**Remarks.** The value is the rank-dependent functional with linear utility $u(x) = x$ and weighting $w = f$. Yaari also shows that in this model aversion to mean-preserving spreads is equivalent to convexity of $f$.

## Depends on

- [Rank-dependent utility functional](rank-dependent-utility-functional.md)

## Proof depends on

None.

## Expansion

- Identify each distribution with its quantile function; mixtures of quantile functions form a mixture space on which dual independence is ordinary independence.
- Apply a von Neumann–Morgenstern type argument to obtain a value linear in quantile functions, $\int_0^1 F^{-1}(s)\,d\phi(s)$.
- Change variables to express the value as $\int_0^1 f(1 - F(t))\,dt$; monotonicity gives $f$ nondecreasing and the normalization fixes $f(0)$ and $f(1)$.

## Sources

- [Yaari, M. E. (1987). The dual theory of choice under risk. Econometrica 55, 95.](https://doi.org/10.2307/1911158)
