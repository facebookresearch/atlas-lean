# Weak absolute equilibrium bias

Use the [technology choice by a net production function](technology-choice-by-a-net-production-function.md), with $\Theta \subseteq \mathbb{R}^K$ convex and $F$ twice continuously differentiable in $(Z, \theta)$. Fix $(\bar Z, \bar L) \in \mathcal Z \times \mathcal L$, write $\theta^* = \theta^*(\bar Z, \bar L)$, and assume:

- $\theta^*(Z, \bar L)$ lies in the interior of $\Theta$ for every $Z \in \mathcal Z$ in a neighborhood of $\bar Z$, and $\bar Z$ is an interior point of $\mathcal Z$;
- the partial derivatives $\partial \theta^*_j / \partial Z$ exist at $(\bar Z, \bar L)$ for $j = 1, \dots, K$;
- the Hessian $\nabla^2_{\theta\theta} F$ of $F$ in $\theta$ at $(\bar Z, \bar L, \theta^*)$ is nonsingular.

**Theorem.** There is weak absolute equilibrium bias at $(\bar Z, \bar L)$:

$$\sum_{j=1}^K \frac{\partial w_Z}{\partial \theta_j} \frac{\partial \theta^*_j}{\partial Z} \ge 0,$$

with strict inequality if $\partial \theta^*_j / \partial Z \ne 0$ for some $j$.

The source assumes only that $\theta^*$ is interior at $(\bar Z, \bar L)$ and derives nonsingularity from the existence of the derivatives of $\theta^*$; this page assumes both the interiority near $\bar Z$ and the nonsingularity.

## Depends on

- [Technology choice by a net production function](technology-choice-by-a-net-production-function.md)

## Proof depends on

- [Nonpositive second derivatives at a local maximum](../../../../Analysis/potential-theory/maximum-principle-for-harmonic-functions/iterated-fderiv-two-nonpos-of-is-local-m.md)

## Proof sketch

A proof page differentiates the first-order condition $\nabla_\theta F(Z, \bar L, \theta^*(Z, \bar L)) = 0$, which holds for $Z$ near $\bar Z$, at $\bar Z$, to get

$$\nabla_Z \theta^* = -[\nabla^2_{\theta\theta} F]^{-1} \nabla^2_{\theta Z} F;$$

identifies $\partial w_Z / \partial \theta_j$ with $\partial^2 F / \partial Z \partial \theta_j$; and concludes that the sum equals

$$-[\nabla^2_{\theta Z} F]^{\top} [\nabla^2_{\theta\theta} F]^{-1} [\nabla^2_{\theta Z} F],$$

which is nonnegative, and positive when $\nabla_Z \theta^* \ne 0$, because the Hessian in $\theta$ is negative semidefinite at the interior maximum (the page linked above) and, being nonsingular, negative definite. Beyond the linked page it needs pages for the first-order condition $\nabla f = 0$ at an interior local maximum of a differentiable function on an open subset of $\mathbb{R}^K$, the chain rule for a $C^1$ map composed with a curve differentiable at a point, and the symmetry of the second derivative of a $C^2$ function, which identifies the mixed partial derivatives and makes a nonsingular negative semidefinite Hessian negative definite.

## Sources

- D. Acemoglu, "Equilibrium bias of technology", *Econometrica* 75(5):1371–1409, 2007, <https://doi.org/10.1111/j.1468-0262.2007.00797.x>: Section 2.1 (Economy D, the net production function (4), Assumption 1 and Proposition 1), Definitions 8, 9 and 12, Theorems 2 and 4 with their proofs, and Lemma 1 of the Appendix. The source states the theorem for its Economies D, C and M, through the reduction of Proposition 1 (and its analogues) to the maximization above.
