# Insulin sensitivity in the oral glucose tolerance model

Insulin sensitivity here measures how much insulin changes the effect of glucose on its own disappearance.
It uses partial derivatives of the glucose rate, not derivatives along a trajectory.

**Theorem.** In the [oral glucose tolerance model](oral-glucose-tolerance-model.md), fix the intestinal absorption
rate $A\ge 0$ and the positive real parameters $\eta$ (bioavailability), $k_{xg},k_{xgi}$ (uptake coefficients)
and $k_\lambda,k_2$ (hepatic production). As a function of blood glucose $G$ and insulin $I$, the glucose rate is

$$
F(G,I)=-(k_{xg}+k_{xgi}I)G+P(G)+\eta A,\qquad P(G)=\frac{k_\lambda}{k_2+G}.
$$

For real $G,I>0$, let $E(G,I)=-\partial F(G,I)/\partial G$, holding insulin fixed. This partial derivative
exists, and differentiating $E$ with respect to insulin at fixed glucose gives the sensitivity

$$
S_I(G,I)=\frac{\partial E}{\partial I}(G,I)=k_{xgi}.
$$

## Depends on

- [Glucose and insulin rates in the oral glucose tolerance test](oral-glucose-tolerance-model.md)

## Proof depends on

- [Glucose dependence of hepatic production in the oral tolerance model](glucose-dependence-of-hepatic-production.md)
- [Derivative of a product of functions with values in a normed algebra](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)

## Sources

- S. Contreras, D. Medina-Ortiz, C. Conca and Á. Olivera-Nappa, *A Novel Synthetic Model of the Glucose-Insulin System for Patient-Wise Inference of Physiological Parameters From Small-Size OGTT Data*, Frontiers in Bioengineering and Biotechnology 8 (2020), 195, [PMC7083079.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC7083079/), Results, equations (4)–(5) and (10), including the identification of the sensitivity coefficient immediately after (10).
