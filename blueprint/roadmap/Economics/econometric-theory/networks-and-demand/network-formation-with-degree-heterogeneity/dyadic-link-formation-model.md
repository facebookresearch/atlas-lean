# Dyadic link formation with degree heterogeneity

Agents $i = 1, \dots, N$ have observed attributes $X_i$ and unobserved scalar *degree heterogeneity* terms $A_i$; for each pair $i \ne j$ a vector of dyad attributes $W_{ij} = W_{ji} \in \mathbb{R}^K$ is formed from $(X_i, X_j)$. The undirected network $D = (D_{ij})_{i<j}$ forms by the rule

$$
D_{ij} = \mathbf{1}\bigl(W_{ij}'\beta_0 + A_i + A_j - U_{ij} \ge 0\bigr),
$$

a link forming when its total surplus is positive, where the idiosyncratic surpluses $U_{ij} = U_{ji}$ are independent across dyads with the standard logistic distribution, independently of $(X, A_0)$. Equivalently, conditional on $(X, A_0)$ the links are independent with

$$
\Pr(D_{ij} = 1 \mid X, A_0) = \frac{\exp(W_{ij}'\beta_0 + A_{i0} + A_{j0})}{1 + \exp(W_{ij}'\beta_0 + A_{i0} + A_{j0})}, \qquad i \ne j.
$$

The term $W_{ij}'\beta_0$ captures homophily; additively separable effects of $X_i$ and $X_j$ are absorbed into the $A_i$. The degree of agent $i$ is $D_{i+} = \sum_{j \ne i} D_{ij}$, and the degree sequence is $D_+ = (D_{1+}, \dots, D_{N+})'$.

## Depends on

None: the definition uses only standard probability and linear-algebra notation (random variables, conditional distributions and expectations, Euclidean vectors).

## Proof depends on

None: this page defines objects and states no result that needs a proof.

## Sources

- B. S. Graham, "An econometric model of network formation with degree heterogeneity", *Econometrica* 85(4):1033–1063, 2017, <https://doi.org/10.3982/ECTA12679>: Section 1, link rule (1) and Assumption 1, with the discussion of conditional independence.
