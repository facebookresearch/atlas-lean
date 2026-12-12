# Chew weighted utility representation

Chew's weighted utility replaces the independence axiom by a weaker mixing condition and evaluates a lottery by a ratio of two expectations, which accommodates the Allais paradox while keeping betweenness.

**Setting.** Let $X = [m, M]$ with $m < M$ and let $\succsim$ be a complete preorder on simple lotteries on $X$ that is continuous and monotone with respect to first-order stochastic dominance, and strictly prefers larger sure prizes. It satisfies *weak independence* if whenever $p \sim q$, for every $\beta \in (0,1)$ there is $\gamma \in (0,1)$ with $\beta p + (1-\beta) r \sim \gamma q + (1-\gamma) r$ for every lottery $r$.

**Theorem (Chew 1983).** The relation $\succsim$ satisfies weak independence if and only if there are a continuous strictly increasing $\varphi \colon X \to \mathbb{R}$ and a continuous $\omega \colon X \to (0, \infty)$ such that $\succsim$ is represented by

$$
V(p) = \frac{\sum_{x} \omega(x)\varphi(x)p(x)}{\sum_{x} \omega(x)p(x)}.
$$

**Remarks.** The denominator is positive because $\omega > 0$. Constant $\omega$ gives expected utility. The certainty equivalent $\varphi^{-1}(V(p))$ is Chew's generalization of the quasilinear mean, which he also used to measure income inequality.

## Depends on

None.

## Proof depends on

- [Dekel implicit expected utility under betweenness](dekel-betweenness-representation.md)

## Expansion

- Weak independence implies betweenness, so each indifference set is a hyperplane section, as in the implicit representation.
- Weak independence further forces all these hyperplanes to share a common projective axis, possibly at infinity on the mass-one slice: for constant weights the distinct expected-utility levels are parallel in that slice.
- A pencil of hyperplanes with a common axis is exactly the level-set family of a ratio of two linear functionals, which gives $\omega$ and $\varphi$.

## Sources

- [Chew, S. H. (1983). A generalization of the quasilinear mean with applications to the measurement of income inequality and decision theory resolving the Allais paradox. Econometrica 51, 1065.](https://doi.org/10.2307/1912052)
