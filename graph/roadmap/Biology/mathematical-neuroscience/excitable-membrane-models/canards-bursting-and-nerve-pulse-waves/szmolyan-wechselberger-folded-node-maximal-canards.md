# Szmolyan-Wechselberger maximal canards at a folded node

A slow-fast system in three dimensions with two slow variables has maximal canards through a folded node: the strong and weak primary canards persist for small $\varepsilon$, and secondary canards with prescribed numbers of small rotations appear, their count set by the folded-node eigenvalue ratio.

Let $x' = f(x,y,\varepsilon)$, $y' = \varepsilon g(x,y,\varepsilon)$ with $x \in \mathbb{R}$, $y \in \mathbb{R}^2$, $f, g$ smooth and $0 < \varepsilon \ll 1$. Assume the critical manifold $S = \{f = 0\}$ is folded along a curve $F$ where $f_x = 0$, $f_{xx} \ne 0$ and $f_y$ has full rank, and that the desingularized reduced flow on $S$ has a folded node $p \in F$ with real eigenvalues $\lambda_s < \lambda_w < 0$, whose ratio is $\mu = \lambda_w / \lambda_s \in (0,1)$.

**Theorem (Szmolyan and Wechselberger, 2001).** Under the hypotheses above, for all sufficiently small $\varepsilon > 0$ the strong primary canard persists as a transverse intersection of the attracting and repelling slow manifolds $S_{a,\varepsilon}$ and $S_{r,\varepsilon}$, and if $\mu^{-1} \notin \mathbb{N}$ the weak primary canard persists as well. Moreover, $S_{a,\varepsilon}$ and $S_{r,\varepsilon}$ twist around the weak canard near $p$, and trajectories passing through the funnel of the folded node make at most

$$
\Big\lfloor \frac{1 + \mu}{2 \mu} \Big\rfloor \quad \text{small rotations before leaving a neighbourhood of } p .
$$

The singular strong and weak canards are the trajectories of the reduced flow tangent to the strong and weak eigendirections of the folded node; the rotation bound is the mechanism behind small-amplitude oscillations near folded nodes.

## Depends on

None.

## Proof depends on

- [Fenichel slow manifold for Michaelis–Menten kinetics](../../../systems-biology/enzyme-kinetics/total-and-reverse-qssa/fenichel-slow-manifold-for-michaelis-menten-kinetics.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Folded singularities of the desingularized reduced flow and the classification of folded nodes, saddles and foci.
2. Blow-up of the folded node, the rescaled chart and the Weber-type variational equation along the weak canard.
3. Transversality of the slow manifolds, persistence of the primary canards and the bound on rotations in the funnel.

## Sources

- [P. Szmolyan and M. Wechselberger, *Canards in R^3*, J. Differential Equations 177 (2001), 419-453](https://doi.org/10.1006/jdeq.2001.4001)
