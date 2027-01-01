# Independent Gaussian edge errors realize Gaussian nodes whose conditional means are positively weighted parent averages

**Lemma (Soraggi and Wiuf, Example 1, single-root case).** Let $G$ be a finite single-root admixture graph with root $\rho$, and let $V_v$ be the original random variable at node $v$. Assume $V_\rho$ is Gaussian. Write $\operatorname{pa}(j)$ for the parents of a nonroot node $j$, with positive incoming proportions $a(j,i)$ summing to one over those parents. In a topological order of $G$, suppose the conditional law of $V_j$ given all earlier node variables is Gaussian with mean $\sum_{i\in\operatorname{pa}(j)}a(j,i)V_i$ and fixed variance $\sigma_j^2>0$.

Take a root variable $\widetilde V_\rho$ with the same law as $V_\rho$. For each edge $i\to j$, take a centered Gaussian error $\eta_{ij}$ of variance $\sigma_j^2/a(j,i)$, with all errors mutually independent and independent of $\widetilde V_\rho$. Define $C_{ij}=\widetilde V_i+\eta_{ij}$ and $\widetilde V_j=\sum_{i\in\operatorname{pa}(j)}a(j,i)C_{ij}$ in topological order. The constructed node variables have the same joint law as the original ones, and $\mathbb E[C_{ij}\mid\widetilde V_i]=\widetilde V_i$ on every edge.

## Proof

Every node generated before $j$ depends only on the root and errors entering earlier nodes. The errors entering $j$ are independent of all those variables. Their weighted sum is centered Gaussian with variance

$$\sum_{i\in\operatorname{pa}(j)}a(j,i)^2\frac{\sigma_j^2}{a(j,i)}=\sigma_j^2.$$

Consequently the constructed root law and each conditional law given the earlier nodes match those of the original model, which yields equality of joint laws by iterating in topological order. In particular, $\widetilde V_i$ is generated before $j$ and is independent of the centered error $\eta_{ij}$. Hence $\mathbb E[\eta_{ij}\mid\widetilde V_i]=0$, giving the required conditional mean of $C_{ij}$.

## Depends on

- [Admixture graph](../admixture-graphs/admixture-graph.md)

## Sources

- S. Soraggi and C. Wiuf, *General theory for stochastic admixture graphs and F-statistics* (2019), <https://doi.org/10.1016/j.tpb.2018.12.002>, Section 3, Example 1 ([arXiv v1, pp. 6–7](https://arxiv.org/pdf/1807.07593v1#page=6)) and Definition 5(ii)–(iii) (p. 6).
