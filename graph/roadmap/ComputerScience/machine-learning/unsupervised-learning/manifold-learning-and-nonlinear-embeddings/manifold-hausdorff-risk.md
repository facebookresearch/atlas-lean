# Minimax Hausdorff risk for manifold estimation

Fix $d<D$, a compact $K\subseteq\mathbb R^D$ and $0<\sigma<\kappa$
such that the class $\mathcal M(\kappa)$ in $K$ is nonempty.
For $M\in\mathcal M(\kappa)$ observe $n\ge 1$ independent points with
law $Q_M$ under perpendicular noise. An estimator $\widehat M_n$ is a
measurable function of these observations taking values in the set of all
manifolds in $\mathbb R^D$, not just those in $\mathcal M(\kappa)$.

The loss at estimate $A$ is the extended Hausdorff distance $H(A,M)$.
In the notation of Genovese et al., with $B\oplus r$ the union of the
open Euclidean balls of radius $r$ centered on $B$, this is

$$
H(A,M)=\inf\{r>0:A\subseteq M\oplus r,\ M\subseteq A\oplus r\}.
$$

The infimum of the empty set of radii is $+\infty$. On nonempty compact
sets this is the ordinary Hausdorff metric. The minimax risk for
$\mathcal Q=\mathcal Q(\kappa,\sigma)$ is

$$
R_n(\mathcal Q)=\inf_{\widehat M_n}\ \sup_{M\in\mathcal M(\kappa)}
\mathbb E_{Q_M^{\otimes n}}\!\left[H(\widehat M_n,M)\right],
$$

where the infimum ranges over all such estimators.

## Depends on

- [Manifolds with a lower bound on reach](manifolds-with-a-lower-bound-on-reach.md)
- [Sampling a manifold with perpendicular noise](perpendicular-noise-sampling.md)
- [Extended Hausdorff distance](../../../../Topology/metric-spaces/hausdorff-distance-between-sets/extended-distance.md)
- [Real-valued Hausdorff distance](../../../../Topology/metric-spaces/hausdorff-distance-between-sets/real-distance.md) (only for finite distances here)
- [The Hausdorff metric on nonempty compact sets](../../../../Topology/metric-spaces/hausdorff-distance-between-sets/metric-on-nonempty-compacts.md)

## Proof depends on

None.

## Sources

- C. R. Genovese, M. Perone-Pacifico, I. Verdinelli and L. Wasserman,
  [*Minimax Manifold Estimation*](https://jmlr.org/papers/volume13/genovese12a/genovese12a.pdf),
  Journal of Machine Learning Research 13 (2012), §1, p. 1264, definitions
  before Theorem 1; §1.2, p. 1265, product laws; §2.2, pp. 1267–1270.
