# Empirical risk minimization for minimum volume sets

For a class $\mathcal G$ of measurable sets with complexity penalty $\phi$, reference measure $\mu$, sample $S$ of size $n\ge1$ and $\alpha,\delta\in(0,1)$, form the empirical feasible class

$$
\widehat{\mathcal G}_\alpha(S)=\{G\in\mathcal G:\widehat P_S(G)\ge\alpha-\phi(G,S,\delta)\}.
$$

The MV-ERM rule chooses any $\widehat G\in\widehat{\mathcal G}_\alpha(S)$ minimizing $\mu(\widehat G)$ there. When the infimum is not attained, a choice within $\varepsilon>0$ of it means a feasible set with volume at most $\inf_{G\in\widehat{\mathcal G}_\alpha(S)}\mu(G)+\varepsilon$. An empty feasible class admits neither choice.

## Depends on

- [Minimum volume at a prescribed mass](minimum-volume-set.md)
- [Distribution-free complexity penalty for a class of sets](minimum-volume-complexity-penalty.md)
- [Empirical measure of a sample](../../../../Probability/large-deviations/sanov-s-theorem/sample-empirical-measure.md)

## Proof depends on

None.

## Sources

- C. D. Scott and R. D. Nowak, [*Learning Minimum Volume Sets*](https://jmlr.org/papers/volume7/scott06a/scott06a.pdf), Journal of Machine Learning Research 7 (2006), §2, p. 669, (4), and §2.5, p. 673.
