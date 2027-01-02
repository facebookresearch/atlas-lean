# Samuelson reciprocity of Stolper-Samuelson and Rybczynski effects

Where the GDP function is twice continuously differentiable, the response of each factor price to a goods price equals the response of that good's output to the factor's endowment: the Stolper-Samuelson and Rybczynski derivative matrices are transposes.

**Setting.** Let $G(p,v)$ be the GDP function of the [factor-endowment economy](competitive-factor-endowment-economy.md). Assume $G$ is twice continuously differentiable on an open set $U\subseteq\mathbb{R}^n_{++}\times\mathbb{R}^m_{++}$; this holds, for example, when $n=m$, near prices and endowments at which all goods are produced, all factor prices are strictly positive and the technique matrix $(a_{ij}(w))$ is nonsingular with smooth unit costs. On $U$ the envelope identities give the supply functions $y(p,v)=\nabla_pG(p,v)$ and factor prices $w(p,v)=\nabla_vG(p,v)$.

**Theorem (Samuelson 1953).** For all $(p,v)\in U$, all factors $i$ and all goods $j$,

$$
\frac{\partial w_i}{\partial p_j}(p,v)=\frac{\partial y_j}{\partial v_i}(p,v).
$$

Equivalently, the Stolper-Samuelson matrix $\partial w/\partial p$ is the transpose of the Rybczynski matrix $\partial y/\partial v$.

**Proof.** Both sides equal $\partial^2G/\partial v_i\,\partial p_j$, by the envelope identities and the symmetry of second derivatives of a twice continuously differentiable function.

## Depends on

- [Competitive constant-returns economy with factor endowments](competitive-factor-endowment-economy.md)

## Proof depends on

None.

## Sources

- [Samuelson (1953), Prices of factors and goods in general equilibrium, Review of Economic Studies](https://doi.org/10.2307/2296256)
