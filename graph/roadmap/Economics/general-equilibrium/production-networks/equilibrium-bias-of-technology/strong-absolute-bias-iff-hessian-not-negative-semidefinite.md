# Strong absolute bias holds exactly when the Hessian is not negative semidefinite

Use the [technology choice by a net production function](technology-choice-by-a-net-production-function.md), with $\Theta \subseteq \mathbb{R}^K$ convex and $F$ twice continuously differentiable in $(Z, \theta)$. Fix $(\bar Z, \bar L) \in \mathcal Z \times \mathcal L$, write $\theta^* = \theta^*(\bar Z, \bar L)$, and assume:

- $\theta^*(Z, \bar L)$ lies in the interior of $\Theta$ for every $Z \in \mathcal Z$ in a neighborhood of $\bar Z$, and $\bar Z$ is an interior point of $\mathcal Z$;
- the partial derivatives $\partial \theta^*_j / \partial Z$ exist at $(\bar Z, \bar L)$ for $j = 1, \dots, K$;
- the Hessian $\nabla^2_{\theta\theta} F$ of $F$ in $\theta$ at $(\bar Z, \bar L, \theta^*)$ is nonsingular.

**Theorem.** There is strong absolute equilibrium bias at $(\bar Z, \bar L)$, that is, $\frac{d w_Z}{dZ} > 0$, if and only if the Hessian $\nabla^2_{(Z,\theta)(Z,\theta)} F$ of $F$ in $(Z, \theta)$ at $(\bar Z, \bar L, \theta^*)$ is not negative semidefinite.

So strong bias requires that $F$ fail to be jointly concave in the factor and the technology near the equilibrium.

## Depends on

- [Technology choice by a net production function](technology-choice-by-a-net-production-function.md)

## Proof depends on

- [Weak absolute equilibrium bias](weak-absolute-equilibrium-bias.md)
- [Nonpositive second derivatives at a local maximum](../../../../Analysis/potential-theory/maximum-principle-for-harmonic-functions/iterated-fderiv-two-nonpos-of-is-local-m.md)

## Proof sketch

A proof page writes the total derivative as $\frac{d w_Z}{dZ} = b - v^{\top} Q^{-1} v$, with $b = \partial^2 F / \partial Z^2$, $v = \nabla^2_{\theta Z} F$ and $Q = \nabla^2_{\theta\theta} F$, using the derivative of $\theta^*$ from [weak absolute equilibrium bias](weak-absolute-equilibrium-bias.md), where $Q$ is negative definite; and shows that the symmetric block matrix $\begin{pmatrix} Q & v \\ v^{\top} & b \end{pmatrix}$ with $Q$ negative definite is negative semidefinite exactly when $b - v^{\top} Q^{-1} v \le 0$ (Lemma 1 of the source, proved in its Appendix). With $E = \begin{pmatrix} I & 0 \\ -v^{\top} Q^{-1} & 1 \end{pmatrix}$, which is invertible,

$$E \begin{pmatrix} Q & v \\ v^{\top} & b \end{pmatrix} E^{\top} = \begin{pmatrix} Q & 0 \\ 0 & b - v^{\top} Q^{-1} v \end{pmatrix},$$

and congruence preserves negative semidefiniteness; with $Q$ negative definite, the block matrix is negative semidefinite exactly when $b - v^{\top} Q^{-1} v \le 0$.

## Sources

- D. Acemoglu, "Equilibrium bias of technology", *Econometrica* 75(5):1371–1409, 2007, <https://doi.org/10.1111/j.1468-0262.2007.00797.x>: Section 2.1 (Economy D, the net production function (4), Assumption 1 and Proposition 1), Definitions 8, 9 and 12, Theorems 2 and 4 with their proofs, and Lemma 1 of the Appendix. The source states the theorem for its Economies D, C and M; the interiority near the factor supply and the nonsingular Hessian are this page's hypotheses, as on the weak-bias page.
