# Robertson–Walker spacetimes are conformally flat

**Theorem.** Every Friedmann–Lemaître–Robertson–Walker metric $-dt^2 + a(t)^2 \gamma_k$, where $\gamma_k$ is a Riemannian three-metric of constant sectional curvature $k$, has identically vanishing Weyl tensor. Hence each point has a neighbourhood conformally isometric to an open subset of Minkowski space.

Setting. $M = I \times \Sigma$ with $I \subset \mathbb{R}$ an open interval, $a : I \to (0, \infty)$ smooth, and $(\Sigma, \gamma_k)$ a three-dimensional Riemannian manifold of constant sectional curvature $k \in \{-1, 0, 1\}$; $g = -dt^2 + a(t)^2 \gamma_k$.

1. The Weyl tensor of $g$ vanishes on $M$.
2. Consequently (Weyl–Schouten, dimension four) $g$ is locally conformally flat.
3. Explicitly, with conformal time $\tau = \int dt/a(t)$, $g = a(\tau)^2 (-d\tau^2 + \gamma_k)$, and the static metric $-d\tau^2 + \gamma_k$ is locally conformal to the Minkowski metric.

## Depends on

None.

## Proof depends on

None.

## Expansion

This node is to be broken down. Its statement needs pages for: Lorentzian metrics and their Riemann, Ricci and Weyl tensors; the conformal invariance of the Weyl tensor with one index raised; the Weyl–Schouten theorem that a metric of dimension at least four is locally conformally flat exactly when its Weyl tensor vanishes; and Riemannian three-metrics of constant sectional curvature.

The Weyl tensor with one index raised is invariant under $g \mapsto e^{2\phi} g$, so part 1 reduces to the static product $-d\tau^2 + \gamma_k$. For $k = 0$ it is flat. For $k = \pm 1$ the product of a line with a space of constant curvature has Weyl tensor zero by direct computation (its curvature is built from the metric and the unit timelike field alone, in the form the Weyl decomposition removes), and Ibison gives explicit conformal maps to Minkowski space. If the model has an initial singularity, the Weyl tensor is zero throughout the regular region as the singularity is approached. This assigns no tensor to a singular slice. The [isotropic singularity](isotropic-cosmological-singularity.md) describes a related conformal boundary condition. The Weyl curvature hypothesis itself, that the actual Big Bang had this property, is a physical proposal and is not asserted here.

## Sources

- M. Ibison, "On the conformal forms of the Robertson-Walker metric", Journal of Mathematical Physics 48 (2007), 122501; arXiv:0704.2788v2, Section I, first sentence (the Weyl tensor of every Robertson–Walker metric vanishes) and Section IV, transformation (24), valid for every $K$, with the conformal factor (27)–(28). https://doi.org/10.1063/1.2815811
- S. W. Hawking and G. F. R. Ellis, *The Large Scale Structure of Space-Time*, Cambridge University Press, 1973, Chapter 5. https://doi.org/10.1017/CBO9780511524646
