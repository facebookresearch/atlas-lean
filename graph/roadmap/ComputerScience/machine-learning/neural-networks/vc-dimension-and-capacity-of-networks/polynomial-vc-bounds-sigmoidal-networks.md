# Polynomial VC bounds for sigmoidal neural networks

Karpinski and Macintyre proved that feedforward networks of standard sigmoid units have VC dimension polynomial in the number of parameters and units, using bounds on the number of connected components of sets defined by Pfaffian functions.

**Theorem (Karpinski–Macintyre, 1997).** Consider a fixed feedforward architecture with $w$ real programmable parameters (weights and biases) and $k$ computation units, each computing the standard sigmoid $\sigma(z) = 1/(1 + e^{-z})$ of an affine function of the network inputs and earlier unit outputs, followed by a threshold of the output unit at $1/2$. Let $\mathcal{C}$ be the class of Boolean functions on $\mathbb{R}^n$ computed by this architecture as the parameters range over $\mathbb{R}^w$. Then $\mathrm{VC}(\mathcal{C}) = O(w^2 k^2)$, with an absolute constant in the $O$.

## Expansion

Fix inputs $x_1, \ldots, x_m$. Each labeling realized on them corresponds to a nonempty set of parameters $\theta \in \mathbb{R}^w$ satisfying the $m$ sign conditions $\mathrm{sign}(N(\theta; x_j) - 1/2)$, so it suffices to bound the number of connected components of the complement of the union of the $m$ hypersurfaces $N(\theta; x_j) = 1/2$. For a single input $x_j$, the function $\theta \mapsto N(\theta; x_j)$ lies in a Pfaffian chain of length $O(k)$ formed by the unit outputs on $x_j$, since $\sigma' = \sigma(1 - \sigma)$; different inputs give different chains. A Warren-type argument (generic perturbation and choice of a point in each component) bounds the number of components by the number of nondegenerate solutions of systems of at most $w$ equations chosen from the $m$ functions; each such system involves at most $w$ chains of length $O(k)$, hence a single chain of length $O(wk)$, and Khovanskii's bound gives $2^{O(w^2k^2)}$ solutions per system. Summing over the $\binom{m}{\le w}$ systems gives at most $2^{O(w^2k^2)}m^{O(w)}$ realizable labelings; comparing with $2^m$ yields $m = O(w^2k^2)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Pfaffian chains and Khovanskii's bound on the number of connected components of Pfaffian sets.
- Counting realizable sign patterns of families of functions on parameter space (Warren- and Milnor-type arguments).
- The reduction from VC dimension to the number of cells of a sign-condition arrangement.

## Depends on

- [VC dimension of sign-activation neural networks](../../supervised-learning/vc-dimension-of-sign-activation-neural-networks.md)

## Proof depends on

- [VC dimension of sign-activation neural networks](../../supervised-learning/vc-dimension-of-sign-activation-neural-networks.md)
- [Sauer bound for the growth function](../../pac-learning/sample-complexity-and-combinatorial-dimensions/growth-function-and-sauer-closed-form/growth-function-le-sum.md)

## Sources

- M. Karpinski and A. Macintyre, "Polynomial bounds for VC dimension of sigmoidal and general Pfaffian neural networks", Journal of Computer and System Sciences 54(1) (1997), 169–176, [doi:10.1006/jcss.1997.1477](https://doi.org/10.1006/jcss.1997.1477) (main theorem for standard sigmoid networks).
