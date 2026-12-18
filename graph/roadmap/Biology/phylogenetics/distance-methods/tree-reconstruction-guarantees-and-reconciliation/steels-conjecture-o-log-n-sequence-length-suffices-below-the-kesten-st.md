# Steel's conjecture: logarithmic sequence length below the Kesten–Stigum threshold

In the Cavender–Farris–Neyman (CFN, binary symmetric) model on unrooted binary trees with $n$ leaves, an edge $e$ of length $d(e)$ carries a transition with probability $p(e) = (1 - e^{-2d(e)})/2$. Put $g^* = \ln(2)/4$ (Daskalakis, Mossel and Roch 2011, Eq. (1)). In the $\Delta$-branch model (Definition 1.1), all edge lengths are multiples of a fixed $\Delta > 0$ and satisfy $0 < f \le d(e) \le g < g^*$. Theorem 1 of the source states: there is a polynomial-time algorithm that reconstructs the tree topology from $k = c(f, g, \Delta)(\log n + \log(1/\delta))$ independent characters with error probability at most $\delta$, where $c(f, g, \Delta) = c(g)/\min\{\Delta^2, f^2\}$; and the value $g^*$ is tight. Since $1 - 2p(e) = e^{-2d(e)}$, the bound $d(e) < g^*$ is the same as $p(e) < p^* = (\sqrt2 - 1)/2^{3/2}$, the root-reconstruction threshold of the CFN model on the binary tree: the source's abstract identifies $p^*$ with the transition point for extremality of the free Gibbs measure of the Ising model on the binary tree, and Steel conjectured that $O(\log n)$ characters suffice below it.

## Expansion

1. The CFN law, its edge transition probabilities, and the discretization with parameters $f$, $g$, and $\Delta$ are specified in the model dependencies.
2. The recursive-majority dependency gives a depth-uniform root-state guarantee below $p^*$. Its proof uses the block-majority noise-reduction estimate of Proposition 2.2, attributed to Mossel (2004).
3. The short-distance guarantee applies to observed leaves. Establish the corresponding guarantees for reconstructed ancestral sequences from logarithmically many characters, including how the estimator handles reconstruction bias and uses disjoint subtrees. Justify how local cherry identification and collision removal maintain the required disjointness and allow the algorithm to finish.
4. Derive the sample-size coefficient $c(g)/\min\{\Delta^2,f^2\}$, including the accuracy required for discretization, the progress bound under exact local information, and the union bound over the resulting distance-estimation calls. Account separately for the polynomial sample lower bound above $g^*$ that the source cites from Mossel (2004) to establish tightness.
5. State the discretized Jukes–Cantor analogue separately, with the sufficient upper edge-length bound $g<g^*/2$ and the sample-size coefficient in Corollary 2.

## Depends on

- [Cfn Flip Prob](../../likelihood-and-parsimony/models-estimators-and-characters-on-trees/long-branch-attraction-in-species-tree-estimation/cfn-flip-prob.md)
- [The CFN probability law on a tree](cfn-tree-law.md)
- [The discretized CFN branch model](cfn-delta-branch-model.md)

## Proof depends on

- [Recursive majority recovers the CFN root with a depth-uniform advantage](cfn-recursive-majority-root-recovery.md)
- [Accuracy of the CFN estimator for short leaf distances](cfn-short-leaf-distance-accuracy.md)

## Sources

- C. Daskalakis, E. Mossel and S. Roch, Evolutionary trees and the Ising model on the Bethe lattice: a proof of Steel's conjecture, Probab. Theory Related Fields 149 (2011), 149–189, Definition 1.1, Eq. (1) and Theorem 1. <https://arxiv.org/abs/math/0509575>
