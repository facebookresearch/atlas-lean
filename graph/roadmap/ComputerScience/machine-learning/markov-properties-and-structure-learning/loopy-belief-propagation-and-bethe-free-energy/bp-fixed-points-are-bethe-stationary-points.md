# Loopy belief propagation fixed points are stationary points of the Bethe free energy

For a pairwise graphical model with strictly positive potentials on any finite graph, the fixed points of loopy belief propagation correspond to the stationary points of the Bethe free energy in the interior of the local polytope, with messages acting as Lagrange multipliers.

**Theorem (Yedidia–Freeman–Weiss).** Let $G=(V,E)$ be a finite graph, $\mathcal X_v$ finite sets, and $p(x)=Z^{-1}\prod_{v}\psi_v(x_v)\prod_{\{u,v\}\in E}\psi_{uv}(x_u,x_v)$ with all potentials strictly positive. The local polytope $\mathbb L(G)$ consists of $b=(b_v,b_{uv})$ with $b\ge0$, $\sum_{x_v}b_v(x_v)=1$, and for every edge $\{u,v\}$ both consistency equations $\sum_{x_v}b_{uv}(x_u,x_v)=b_u(x_u)$ and $\sum_{x_u}b_{uv}(x_u,x_v)=b_v(x_v)$. The Bethe free energy is

$$
F_{\mathrm{Bethe}}(b)=-\sum_{\{u,v\}\in E}\sum_{x_u,x_v}b_{uv}\log\psi_{uv}-\sum_v\sum_{x_v}b_v\log\psi_v-\sum_{\{u,v\}\in E}H(b_{uv})+\sum_v(d_v-1)H(b_v),
$$

where $d_v$ is the degree of $v$ and $H$ is Shannon entropy. Then a belief vector $b$ in the relative interior of $\mathbb L(G)$ (all entries positive) is a stationary point of $F_{\mathrm{Bethe}}$ restricted to $\mathbb L(G)$ if and only if $b$ is the belief vector of a fixed point of the sum-product algorithm with strictly positive messages, messages being identified up to positive constant factors. On a tree, $F_{\mathrm{Bethe}}$ is the exact variational free energy and its minimum is $-\log Z$.

## Expansion

Write the Lagrangian of $F_{\mathrm{Bethe}}$ with multipliers for normalization and for both marginalization equations of each edge, set its derivatives to zero, and identify exponentials of the marginalization multipliers with products of incoming messages; the stationarity equations become the belief propagation update equations, with message scale absorbed by normalization multipliers. A good expansion adds pages for the local polytope, the Bethe free energy, the Lagrangian computation and the tree case linking to exact belief propagation.

## Depends on

- [Belief propagation is exact on trees](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/sum-weight-mul-eq-belief.md)
- [Gibbs variational principle, upper bound](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/exponential-families/sum-mul-inner-sub-log-le.md)
- [Log-partition (cumulant) function of a finite exponential family](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/exponential-families/log-partition.md)

## Proof depends on

- [Belief propagation is exact on trees](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/sum-weight-mul-eq-belief.md)
- [Gibbs variational principle, upper bound](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/exponential-families/sum-mul-inner-sub-log-le.md)
- [Log-partition (cumulant) function of a finite exponential family](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/exponential-families/log-partition.md)

## Sources

- J. S. Yedidia, W. T. Freeman, Y. Weiss, *Constructing free-energy approximations and generalized belief propagation algorithms*, IEEE Transactions on Information Theory 51(7):2282-2312, 2005. Sections III-V (Bethe approximation and the fixed-point correspondence). <https://doi.org/10.1109/TIT.2005.850085>
