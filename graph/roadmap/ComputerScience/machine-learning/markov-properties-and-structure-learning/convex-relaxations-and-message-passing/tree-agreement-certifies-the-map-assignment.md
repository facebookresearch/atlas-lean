# Tree-reweighted max-product: tree agreement certifies the MAP assignment

If one configuration is simultaneously optimal for every tree in a convex tree decomposition of a graphical model, it is a MAP configuration of the full model; tree-reweighted max-product searches for such agreement.

**Theorem (tree agreement).** Let $E_\theta(x)=\langle\theta,\phi(x)\rangle$ be the score of a pairwise model on a finite connected graph $G$ with nonempty finite state spaces, where $\phi$ consists of the indicators of the states at each vertex and of the pairs of states at each edge. Let $\rho$ be a distribution over spanning trees $T$ of $G$ that covers every edge ($\rho_e>0$ for all $e\in E$), and let $\theta(T)$ be parameters supported on $T$ with $\sum_T\rho(T)\theta(T)=\theta$; such decompositions exist because every edge is covered. Then

$$
\max_x E_\theta(x)\le\sum_T\rho(T)\max_x E_{\theta(T)}(x),
$$

and if some $x^\ast$ attains $\max_xE_{\theta(T)}(x)$ for every $T$ with $\rho(T)>0$, then $x^\ast$ maximizes $E_\theta$. For fixed $\rho$, the minimum of the right side over all such decompositions equals the value $\max_{\tau\in\mathbb L(G)}\langle\theta,\tau\rangle$ of the linear-programming relaxation over the local polytope, and fixed points of tree-reweighted max-product satisfying a strong tree agreement condition yield such an $x^\ast$.

## Expansion

The inequality is convexity of the maximum; agreement makes every term attained at the same point, so equality holds at $x^\ast$. Lagrangian duality identifies the optimal decomposition bound with the linear program over the local polytope. For a disconnected graph one applies the result to each component with spanning trees replaced by spanning trees of the components. A good expansion adds pages for convex tree decompositions, the dual linear program and the fixed-point conditions of tree-reweighted max-product.

## Depends on

- [Belief propagation is exact on trees](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/sum-weight-mul-eq-belief.md)
- [The Viterbi path is a most probable path](../../probabilistic-graphical-models/hidden-markov-models/path-prob-le-viterbi-path.md)

## Proof depends on

- [Belief propagation is exact on trees](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/sum-weight-mul-eq-belief.md)
- [Max-product decoding finds a MAP assignment](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/weight-le-weight-decode.md)
- [The local consistency polytope equals the marginal polytope exactly for forests after deleting one-state variables](local-polytope-equals-marginal-polytope-on-trees.md)

## Sources

- M. J. Wainwright, T. S. Jaakkola, A. S. Willsky, *MAP estimation via agreement on trees: message-passing and linear programming*, IEEE Transactions on Information Theory 51(11):3697-3717, 2005. Sections III-IV (tree agreement and the LP relaxation). <https://doi.org/10.1109/TIT.2005.856938>
