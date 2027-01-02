# Generalized belief propagation fixed points are stationary points of the region-based free energy

Generalized belief propagation on a valid region graph has as fixed points exactly the interior stationary points of the region-based Kikuchi free energy, beliefs being identified rather than raw messages.

**Theorem (region-based free energy).** Let $p(x)\propto\prod_{a\in F}\psi_a(x_a)$ with strictly positive factors on finite sets. A region graph is a directed acyclic graph whose vertices are regions $r=(V_r,F_r)$, with $V_r$ a set of variables and $F_r$ a set of factors $a$ with $x_a$ depending only on $V_r$, and whose edges go from a region $r$ to a region $s$ with $V_s\subseteq V_r$ and $F_s\subseteq F_r$; counting numbers are $c_r=1-\sum_{s\in\operatorname{anc}(r)}c_s$. Assume validity: for every variable $v$ and every factor $a$, the regions containing it induce a connected subgraph of the region graph, and $\sum_{r\ni v}c_r=1$, $\sum_{r\ni a}c_r=1$. Let

$$
F(\{b_r\})=\sum_r c_r\Big(-\sum_{x_r}b_r(x_r)\sum_{a\in F_r}\log\psi_a(x_a)-H(b_r)\Big),
$$

minimized over region beliefs $b_r>0$ that are normalized and satisfy $\sum_{x_{V_r\setminus V_s}}b_r=b_s$ along every edge $r\to s$. Then the stationary points of $F$ under these constraints are exactly the region beliefs of fixed points of parent-to-child generalized belief propagation with strictly positive messages. The Bethe free energy is the case of regions $\{a\}\cup V_a$ and single variables.

## Expansion

As for loopy belief propagation, the Lagrangian of the constrained free energy is stationary exactly when region beliefs equal products of factors and incoming messages from parents of the region and of its descendants. Validity makes the energy term exact and, through connectedness of the regions containing each variable, makes edge-wise consistency imply that all regions agree on each variable's marginal. A good expansion adds pages for region graphs, counting numbers and validity, the Kikuchi construction, and the message equations of parent-to-child generalized belief propagation.

## Depends on

- [Belief propagation is exact on trees](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/sum-weight-mul-eq-belief.md)
- [Gibbs variational principle, upper bound](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/exponential-families/sum-mul-inner-sub-log-le.md)

## Proof depends on

- [Belief propagation is exact on trees](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/sum-weight-mul-eq-belief.md)
- [Gibbs variational principle, upper bound](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/exponential-families/sum-mul-inner-sub-log-le.md)
- [Loopy belief propagation fixed points are stationary points of the Bethe free energy](bp-fixed-points-are-bethe-stationary-points.md)

## Sources

- J. S. Yedidia, W. T. Freeman, Y. Weiss, *Constructing free-energy approximations and generalized belief propagation algorithms*, IEEE Transactions on Information Theory 51(7):2282-2312, 2005. Sections VI-VIII, region graph conditions including equation (100). <https://doi.org/10.1109/TIT.2005.850085>
