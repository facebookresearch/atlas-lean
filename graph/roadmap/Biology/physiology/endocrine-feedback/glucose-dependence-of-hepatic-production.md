# Glucose dependence of hepatic production in the oral tolerance model

The liver's contribution to the [oral glucose tolerance model](oral-glucose-tolerance-model.md) depends on blood
glucose. The differential equation for this dependence uses glucose concentration, not time, as its independent variable.

**Theorem.** For positive real parameters $k_\lambda,k_2$, let $P:(0,\infty)\to\mathbb R$ be the model's hepatic
glucose production rate, $P(G)=k_\lambda/(k_2+G)$. At every real glucose concentration $G>0$, $P$ has derivative

$$
\frac{dP}{dG}(G)=-\frac{P(G)}{G}\left(1-\frac{k_2}{k_\lambda}P(G)\right).
$$

## Depends on

- [Glucose and insulin rates in the oral glucose tolerance test](oral-glucose-tolerance-model.md)

## Proof depends on

- [The punctured slope criterion](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivatives-as-limits-of-divided-differences/the-punctured-slope-criterion.md)

## Sources

- S. Contreras, D. Medina-Ortiz, C. Conca and Á. Olivera-Nappa, *A Novel Synthetic Model of the Glucose-Insulin System for Patient-Wise Inference of Physiological Parameters From Small-Size OGTT Data*, Frontiers in Bioengineering and Biotechnology 8 (2020), 195, [PMC7083079.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC7083079/), Results, hepatic glucose production, equations (5)–(6) and the statement between them.
