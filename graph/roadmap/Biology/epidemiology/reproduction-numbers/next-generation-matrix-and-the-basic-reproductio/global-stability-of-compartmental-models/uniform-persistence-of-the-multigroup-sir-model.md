# Uniform persistence of the multigroup SIR model above threshold

For groups $k=1,\dots,n$, $n\ge1$, consider the multigroup SIR model with immunization, without its recovered classes:

$$
\dot S_k=(1-p_k)\Lambda_k-(d^S_k+\theta_k)S_k-\sum_{j=1}^n\beta_{kj}S_kI_j,\qquad
\dot I_k=\sum_{j=1}^n\beta_{kj}S_kI_j-(d^I_k+\epsilon_k+\gamma_k)I_k .
$$

All parameters are nonnegative, $\Lambda_k,d^S_k,d^I_k,d^R_k>0$ and $0\le p_k<1$. Put $S_k^0=(1-p_k)\Lambda_k/(d^S_k+\theta_k)>0$. Let $\Gamma$ be the [feasible region](invariant-region-of-the-multigroup-sir-model.md): $S_k,I_k\ge0$, $S_k\le S_k^0$ and $S_k+I_k\le\Lambda_k/\min(d^S_k,d^I_k+\epsilon_k,d^R_k)$ for every $k$.

Let $R_0$ be the [basic reproduction number](../../../sir-seir-and-sis-models/global-stability-of-multigroup-sir-epidemics/r0.md), the spectral radius of the matrix with entries $\beta_{kj}S_k^0/(d^I_k+\epsilon_k+\gamma_k)$. Assume that $(\beta_{kj})$ is [irreducible](../../../../../Analysis/numerical-analysis/numerical-linear-algebra/stationary-iterative-methods/irreducible-matrix.md): for every nonempty proper set $K$ of groups there are $k\in K$ and $j\notin K$ with $\beta_{kj}>0$. This is no condition when $n=1$.

If $R_0>1$, then the system is uniformly persistent: there is a constant $c>0$, which depends only on the parameters, such that every solution that starts in $\Gamma$ with $I_k(0)>0$ for at least one $k$ satisfies

$$
\liminf_{t\to\infty}S_k(t)\ge c\quad\text{and}\quad\liminf_{t\to\infty}I_k(t)\ge c\qquad\text{for every group }k.
$$

In particular this holds, with the same $c$, for every solution that starts in the [interior of $\Gamma$](../../../sir-seir-and-sis-models/global-stability-of-multigroup-sir-epidemics/interior-feasible.md).

## Depends on

- [Params](../../../sir-seir-and-sis-models/global-stability-of-multigroup-sir-epidemics/params.md), [Admissible](../../../sir-seir-and-sis-models/global-stability-of-multigroup-sir-epidemics/admissible.md) and [Field](../../../sir-seir-and-sis-models/global-stability-of-multigroup-sir-epidemics/field.md), for the model and its standing hypotheses.
- [Susceptible DFE](../../../sir-seir-and-sis-models/global-stability-of-multigroup-sir-epidemics/susceptible-dfe.md), for $S_k^0$.
- [Basic reproduction number](../../../sir-seir-and-sis-models/global-stability-of-multigroup-sir-epidemics/r0.md)
- [Irreducible matrix](../../../../../Analysis/numerical-analysis/numerical-linear-algebra/stationary-iterative-methods/irreducible-matrix.md)
- [The feasible region of the multigroup SIR model is positively invariant](invariant-region-of-the-multigroup-sir-model.md)
- [Interior Feasible](../../../sir-seir-and-sis-models/global-stability-of-multigroup-sir-epidemics/interior-feasible.md)

## Proof depends on

- [Positive left Perron vector of an irreducible matrix](../../../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/left-perron-vector-of-an-irreducible-matrix.md), for $n\ge2$.

## Expansion

A good expansion proves three bounds with constants independent of the solution: a lower bound for the susceptible coordinates, a lower bound for one positive linear combination of the infected coordinates, and its passage to every infected coordinate through irreducibility.

## Related results

- [Guo–Li–Shuai theorem](../../../sir-seir-and-sis-models/global-stability-of-multigroup-sir-epidemics/exists-endemic-globally-stable.md), on the endemic equilibrium in the same case $R_0>1$.

## Sources

- H. Guo, M. Y. Li and Z. Shuai, Global stability of the endemic equilibrium of multigroup SIR epidemic models, Can. Appl. Math. Q. 14 (2006), 259–284, Eqs. (1.3), (1.4) and (1.7) for the model, the region and the matrix, and Proposition 3.1 for uniform persistence in the interior of $\Gamma$ (not read; unverified). The assertion for all solutions with some $I_k(0)>0$ is derived here.
