# Desroches-Krupa-Rodrigues canards as excitability thresholds

In planar slow-fast neuron models, the repelling slow manifold continued past the lower fold acts as the firing threshold: trajectories on one side return without a spike, those on the other side fire, and the inflection set of the flow approximates this threshold near the fold.

Let $\dot v = f(v,w)$, $\dot w = \varepsilon g(v,w)$ with $f, g$ smooth and $0 < \varepsilon \ll 1$, have a cubic-shaped critical manifold $\{f = 0\}$ with attracting outer branches, a repelling middle branch $S_r$ on which $\partial_v f > 0$, and nondegenerate folds, and a unique equilibrium that is stable and lies on the lower attracting branch close to the lower fold (excitable regime). Assume, as given by Fenichel's persistence theorem for normally hyperbolic manifolds, that every compact piece $K \subset S_r$ bounded away from the folds perturbs for small $\varepsilon$ to a locally invariant repelling slow manifold $K_\varepsilon$ with Hausdorff distance $O(\varepsilon)$ from $K$, and let $S_{r,\varepsilon}$ be the continuation of $K_\varepsilon$ by the flow.

**Theorem (Desroches, Krupa and Rodrigues, 2013).** Under the hypotheses above, for all sufficiently small $\varepsilon > 0$ the continued manifold $S_{r,\varepsilon}$ separates the phase plane near the lower fold into two regions: initial conditions on one side relax to the equilibrium after a small excursion, while those on the other side make a large excursion to the upper attracting branch (a spike). Moreover the threshold is $O(\varepsilon)$-close to the critical manifold away from the folds,

$$
\operatorname{dist}_H\big(K_\varepsilon, K\big) = O(\varepsilon) \quad \text{for every compact } K \subset S_r \text{ away from the folds},
$$

and near the lower fold the inflection set $I = \{(v,w) : \det(\dot{\mathbf x}, \ddot{\mathbf x}) = 0\}$ of the flow gives a computable approximation of $S_{r,\varepsilon}$, which Desroches, Krupa and Rodrigues establish for the models they analyse; the firing threshold is thus a curve determined by the flow rather than a fixed voltage.

## Depends on

None.

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../../../Analysis/ordinary-differential-equations/picard-iteration/picard-lindelof-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Repelling slow manifold of an excitable planar slow-fast model and its continuation near the lower fold.
2. Fenichel estimate for the repelling slow manifold and the inflection set of the vector field as its approximation near the fold.
3. Threshold theorem: sub- and suprathreshold responses on the two sides of the continued manifold.

## Sources

- [M. Desroches, M. Krupa and S. Rodrigues, *Inflection, canards and excitability threshold in neuronal models*, J. Math. Biol. 67 (2013), 989-1017](https://doi.org/10.1007/s00285-012-0576-z)
