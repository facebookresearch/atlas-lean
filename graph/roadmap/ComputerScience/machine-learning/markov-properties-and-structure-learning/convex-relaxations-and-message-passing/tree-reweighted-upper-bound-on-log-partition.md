# Tree-reweighted convex upper bound on the log partition function

Averaging tree-structured relaxations gives a convex upper bound on the log partition function in which edge mutual informations are discounted by their appearance probabilities in a random spanning tree.

**Theorem (tree-reweighted bound).** Let $p_\theta(x)=\exp(\langle\theta,\phi(x)\rangle-A(\theta))$ be a pairwise exponential family on a finite connected graph $G=(V,E)$ with finite state spaces and sufficient statistics the node and edge indicator functions, and let $\rho$ be a probability distribution over spanning trees of $G$ with edge appearance probabilities $\rho_e=\rho(\{T:e\in T\})\in[0,1]$. Then

$$
A(\theta)\le\max_{\tau\in\mathbb L(G)}\Big\{\langle\theta,\tau\rangle+\sum_{v\in V}H(\tau_v)-\sum_{e\in E}\rho_e\,I(\tau_e)\Big\},
$$

where $\mathbb L(G)$ is the local polytope and $I(\tau_{uv})$ is the mutual information of the pairwise pseudomarginal; the bound is finite and the objective is concave. If $\rho_e>0$ for every edge, the maximizer in the relative interior of $\mathbb L(G)$ is characterized by the fixed points of tree-reweighted belief propagation, whose updates involve $\theta_e/\rho_e$. If $G$ is a tree and $\rho$ is the point mass on $G$, the bound is an equality.

## Expansion

For any decomposition $\theta=\sum_T\rho(T)\theta(T)$ into tree-supported parameters, convexity of $A$ gives $A(\theta)\le\sum_T\rho(T)A(\theta(T))$; optimizing over decompositions and dualizing, the exact tree entropies combine into the reweighted entropy over the local polytope. Edges with $\rho_e=0$ are allowed in the bound by a limit: mix $\rho$ with weight $1/k$ of the uniform distribution on spanning trees, which gives every edge positive probability, and let $k\to\infty$; the right side is continuous in $(\rho_e)$, since $\mathbb L(G)$ is compact. For such edges the message-passing characterization does not apply. A good expansion adds pages for spanning-tree polytopes and edge appearance probabilities, the exact variational formula on trees, and the Lagrangian dual that yields tree-reweighted message passing.

## Depends on

- [Log-partition (cumulant) function of a finite exponential family](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/exponential-families/log-partition.md)
- [Gibbs variational principle, upper bound](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/exponential-families/sum-mul-inner-sub-log-le.md)
- [Belief propagation is exact on trees](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/sum-weight-mul-eq-belief.md)

## Proof depends on

- [Log-partition (cumulant) function of a finite exponential family](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/exponential-families/log-partition.md)
- [Gibbs variational principle, upper bound](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/exponential-families/sum-mul-inner-sub-log-le.md)
- [Belief propagation is exact on trees](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/sum-weight-mul-eq-belief.md)
- [The local consistency polytope equals the marginal polytope exactly for forests after deleting one-state variables](local-polytope-equals-marginal-polytope-on-trees.md)

## Sources

- M. J. Wainwright, T. S. Jaakkola, A. S. Willsky, *A new class of upper bounds on the log partition function*, IEEE Transactions on Information Theory 51(7):2313-2335, 2005. Sections III-IV (convex combinations of trees and the dual variational problem). <https://doi.org/10.1109/TIT.2005.850091>
