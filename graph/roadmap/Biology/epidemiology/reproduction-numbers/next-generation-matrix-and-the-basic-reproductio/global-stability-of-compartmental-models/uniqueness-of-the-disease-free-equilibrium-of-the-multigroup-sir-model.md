# No endemic equilibrium of the multigroup SIR model when $R_0\le1$

For groups $k=1,\dots,n$, $n\ge1$, consider the multigroup SIR model with immunization, without its recovered classes:

$$
\dot S_k=(1-p_k)\Lambda_k-(d^S_k+\theta_k)S_k-\sum_{j=1}^n\beta_{kj}S_kI_j,\qquad
\dot I_k=\sum_{j=1}^n\beta_{kj}S_kI_j-(d^I_k+\epsilon_k+\gamma_k)I_k .
$$

All parameters are nonnegative, $\Lambda_k,d^S_k,d^I_k,d^R_k>0$ and $0\le p_k<1$. Put $S_k^0=(1-p_k)\Lambda_k/(d^S_k+\theta_k)>0$.

Let $R_0$ be the [basic reproduction number](../../../sir-seir-and-sis-models/global-stability-of-multigroup-sir-epidemics/r0.md), the spectral radius of the matrix with entries $\beta_{kj}S_k^0/(d^I_k+\epsilon_k+\gamma_k)$. Assume that $(\beta_{kj})$ is [irreducible](../../../../../Analysis/numerical-analysis/numerical-linear-algebra/stationary-iterative-methods/irreducible-matrix.md): for every nonempty proper set $K$ of groups there are $k\in K$ and $j\notin K$ with $\beta_{kj}>0$. This is no condition when $n=1$.

If $R_0\le1$, then the only equilibrium of the system with all $S_k,I_k\ge0$ is the disease-free equilibrium $P_0=(S_1^0,\dots,S_n^0,0,\dots,0)$. The case $R_0=1$ is included.

## Depends on

- [Params](../../../sir-seir-and-sis-models/global-stability-of-multigroup-sir-epidemics/params.md), [Admissible](../../../sir-seir-and-sis-models/global-stability-of-multigroup-sir-epidemics/admissible.md) and [Field](../../../sir-seir-and-sis-models/global-stability-of-multigroup-sir-epidemics/field.md), for the model and its standing hypotheses.
- [Susceptible DFE](../../../sir-seir-and-sis-models/global-stability-of-multigroup-sir-epidemics/susceptible-dfe.md), for $S_k^0$.
- [Basic reproduction number](../../../sir-seir-and-sis-models/global-stability-of-multigroup-sir-epidemics/r0.md)
- [Irreducible matrix](../../../../../Analysis/numerical-analysis/numerical-linear-algebra/stationary-iterative-methods/irreducible-matrix.md)

## Proof depends on

- [The feasible region of the multigroup SIR model is positively invariant](invariant-region-of-the-multigroup-sir-model.md), for the position of the equilibria.
- [Positive left Perron vector of an irreducible matrix](../../../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/left-perron-vector-of-an-irreducible-matrix.md), for $n\ge2$.

## Expansion

A good expansion treats $R_0<1$ and $R_0=1$ separately: only the second case uses the susceptible equations.

## Sources

- H. Guo, M. Y. Li and Z. Shuai, Global stability of the endemic equilibrium of multigroup SIR epidemic models, Can. Appl. Math. Q. 14 (2006), 259–284, Eqs. (1.3) and (1.7) for the model and the matrix, and Proposition 3.1 for the statement (not read; unverified). The uniqueness is derived here.
