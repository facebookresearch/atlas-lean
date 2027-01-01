# Ergin–Sarver unique costly contemplation representation

Menu preferences averse to contingent planning are represented as if the decision maker chooses how much costly information to acquire about future tastes before picking from the menu, with identification of the reduced-form measures and their costs up to the stated normalizations.

**Setting.** Let $Z$ be a finite prize set, $\Delta(Z)$ its lotteries, and $\mathcal{A}$ the nonempty closed subsets of $\Delta(Z)$ with the Hausdorff metric and pointwise mixtures. Aversion to contingent planning: $A\sim B$ implies $A\succsim\alpha A+(1-\alpha)B$ for $\alpha\in(0,1)$.

**Theorem (Ergin and Sarver 2010).** The preference $\succsim$ on $\mathcal{A}$ satisfies the axioms of the paper (weak order, strong continuity, monotonicity, independence of degenerate decisions, aversion to contingent planning, and a ranking of singleton menus that is not constant) if and only if there is a costly contemplation representation. Its strategies are sub-σ-algebras $\mathcal G$ of one subjective probability space carrying an integrable random expected-utility vector. Let $\mathcal{U}$ be the space of expected-utility vectors and $\mathcal{M}$ the family of distributions $G$ of the posterior mean utility vector induced by those strategies, with a common mean that is nonconstant on singleton lotteries. Each strategy has a nonnegative cost; for the displayed formula, $c(G)$ is the least attainable cost of a strategy inducing $G$, or its infimum if not attained. The original formulation requires the maximum over strategies to be attained, and its value is

$$
V(A)=\max_{G\in\mathcal{M}}\Bigl[\int_{\mathcal{U}}\max_{p\in A}u(p)\,dG(u)-c(G)\Bigr]
$$

which represents $\succsim$. Uniqueness applies to the paper's reduced-form representation (Theorem 4): two reduced-form measure sets and cost functions differ only by a common positive scale and an additive constant in the cost. The underlying subjective probability space need not be unique.

## Expansion

- Represent $\succsim$ by a Lipschitz functional on support functions of menus.
- Use aversion to contingent planning to show the functional is convex, hence a supremum of affine functionals.
- Interpret each affine functional as an information structure over subjective states, with intercept as cost.
- Derive uniqueness of the minimal representation by convex duality.

## Depends on

- [Kreps preference-for-flexibility representation](kreps-preference-for-flexibility.md)

## Proof depends on

None.

## Sources

- [Ergin and Sarver (2010), A Unique Costly Contemplation Representation, Econometrica 78](https://doi.org/10.3982/ecta7801)
