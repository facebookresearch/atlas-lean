# The feasible region of the multigroup SIR model is positively invariant

For groups $k=1,\dots,n$, $n\ge1$, consider the multigroup SIR model with immunization, without its recovered classes:

$$
\dot S_k=(1-p_k)\Lambda_k-(d^S_k+\theta_k)S_k-\sum_{j=1}^n\beta_{kj}S_kI_j,\qquad
\dot I_k=\sum_{j=1}^n\beta_{kj}S_kI_j-(d^I_k+\epsilon_k+\gamma_k)I_k .
$$

All parameters are nonnegative, $\Lambda_k,d^S_k,d^I_k,d^R_k>0$ and $0\le p_k<1$. Put $S_k^0=(1-p_k)\Lambda_k/(d^S_k+\theta_k)>0$. Put $d^*_k=\min(d^S_k,\,d^I_k+\epsilon_k,\,d^R_k)>0$; the rates $d^R_k$ enter only here. The *feasible region* is

$$
\Gamma=\Bigl\{(S,I)\in\mathbb R^{2n}:\ S_k\ge0,\ I_k\ge0,\ S_k\le S_k^0,\ S_k+I_k\le\Lambda_k/d^*_k\ \text{for every }k\Bigr\}.
$$

The set $\Gamma$ is compact. For every initial state in $\Gamma$ the system has exactly one solution on $[0,\infty)$, and this solution stays in $\Gamma$. Every equilibrium of the system with all $S_k,I_k\ge0$ lies in $\Gamma$.

## Depends on

- [Params](../../../sir-seir-and-sis-models/global-stability-of-multigroup-sir-epidemics/params.md), [Admissible](../../../sir-seir-and-sis-models/global-stability-of-multigroup-sir-epidemics/admissible.md) and [Field](../../../sir-seir-and-sis-models/global-stability-of-multigroup-sir-epidemics/field.md), for the model and its standing hypotheses.
- [Susceptible DFE](../../../sir-seir-and-sis-models/global-stability-of-multigroup-sir-epidemics/susceptible-dfe.md), for $S_k^0$.
- [Interior Feasible](../../../sir-seir-and-sis-models/global-stability-of-multigroup-sir-epidemics/interior-feasible.md), for the inequalities that define $\Gamma$.

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md)
- [Solutions of locally Lipschitz ODEs that leave every compact set](../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md)
- [Forward invariance of a polyhedron (Nagumo)](../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/maps-to-polyhedron.md)

## Expansion

A good expansion proves the invariance of the nonnegative orthant and of the two upper bounds separately, and then deduces existence on $[0,\infty)$ from compactness.

## Sources

- H. Guo, M. Y. Li and Z. Shuai, Global stability of the endemic equilibrium of multigroup SIR epidemic models, Can. Appl. Math. Q. 14 (2006), 259–284, Eq. (1.3) for the model and Eq. (1.4) for $\Gamma$ (not read; unverified). The assertions are derived here.
