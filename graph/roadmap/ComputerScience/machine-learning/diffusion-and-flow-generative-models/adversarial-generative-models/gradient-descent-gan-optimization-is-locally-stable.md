# Gradient-descent GAN optimization is locally stable

Gradient-descent GAN dynamics are locally exponentially stable at equilibria satisfying explicit realizability and nondegeneracy assumptions, unregularized WGAN dynamics can have limit cycles, and a gradient-norm regularizer on the generator is a sufficient fix.

**Theorem (gradient-descent GAN optimization is locally stable).** Let $V(\theta_D, \theta_G) = \mathbb{E}_{x \sim p_{\mathrm{data}}}\bigl[ f(D_{\theta_D}(x)) \bigr] + \mathbb{E}_{z \sim p_z}\bigl[ f(-D_{\theta_D}(G_{\theta_G}(z))) \bigr]$ with $f$ concave, and consider the simultaneous gradient flow

$$
\dot\theta_D = \nabla_{\theta_D} V(\theta_D, \theta_G), \qquad \dot\theta_G = -\nabla_{\theta_G} V(\theta_D, \theta_G).
$$

An equilibrium $(\theta_D^\star, \theta_G^\star)$ is locally exponentially stable if every trajectory started close enough to it converges to it at an exponential rate (relative to the set of nearby equilibria where these are not isolated, as in the source's definition). Let $K_{DD} = \mathbb{E}_{p_{\mathrm{data}}}[\nabla_{\theta_D} D(x) \nabla_{\theta_D} D(x)^\top]$ and $K_{DG}$ the generator–discriminator interaction matrix at the equilibrium. Assume

- (I) $p_{G_{\theta_G^\star}} = p_{\mathrm{data}}$ and $D_{\theta_D^\star}(x) = 0$ for all $x \in \operatorname{supp}(p_{\mathrm{data}})$ (or the source's non-realizable variant with a discriminator linear in its parameters);
- (II) $f'(0) \ne 0$ and $f''(0) < 0$;
- (III) and (IV) the source's nondegeneracy conditions: $K_{DD}$ and $K_{DG}^\top K_{DG}$ are positive definite on the complements of the subspaces along which the equilibria extend, with $\nabla_{\theta_G}$ of the discriminator-relevant quantities locally constant along those subspaces,

for $(\theta_D^\star, \theta_G^\star)$ and for the other equilibria in a small neighbourhood. Then:

1. the flow is locally exponentially stable at $(\theta_D^\star, \theta_G^\star)$, with rate governed by the eigenvalues of the Jacobian with strictly negative real part, bounded in terms of $f''(0) f'(0)^2 \lambda^{(+)}_{\min}(K_{DD}) \lambda^{(+)}_{\min}(K_{DG}^\top K_{DG})$;
2. for the Wasserstein objective, $f(t) = t$, the unregularized flow need not be asymptotically stable: since $f''(0) = 0$, the Jacobian restricted to the discriminator block vanishes, and the source exhibits a system whose trajectories cycle around the equilibrium;
3. if the generator instead follows $\dot\theta_G = -\nabla_{\theta_G}\bigl( V + \eta \|\nabla_{\theta_D} V\|^2 \bigr)$, the standard system is still locally exponentially stable under the same conditions for $0 < \eta < 1/(2\lambda_{\max}(-J_{DD}))$, and, under analogous conditions, the regularized Wasserstein system is locally exponentially stable for every $\eta > 0$.

Item 3 is a sufficient condition for stability of the Wasserstein system; it does not assert that the regularizer is necessary.

## Expansion

Linearizing at the equilibrium, Assumption I makes the generator–generator block of the Jacobian vanish, the discriminator block is $2 f''(0) K_{DD}$, and the off-diagonal blocks are $\pm f'(0) K_{DG}$; a lemma on block matrices of the form $\begin{pmatrix} -Q & P \\ -P^\top & 0 \end{pmatrix}$ with $Q \succ 0$ and $P$ of full column rank shows that all eigenvalues have negative real part. For $f(t) = t$ the block $Q$ vanishes and the eigenvalues are purely imaginary, which permits cycles; the regularizer adds a negative definite generator block $-\eta \cdot 2 f'(0)^2 K_{DG}^\top K_{DG}$. Pages needed: local exponential stability and linearization, the block-matrix eigenvalue lemma, the Jacobian at a realizable equilibrium, and the regularized Jacobian.

## Depends on

None.

## Proof depends on

None.

## Sources

- V. Nagarajan and J. Z. Kolter, *Gradient descent GAN optimization is locally stable*, Advances in Neural Information Processing Systems 30 (NeurIPS 2017), 2017; numbering of arXiv:1706.04156v3, Assumptions I-IV and Theorems 3.1 and 3.2. <https://arxiv.org/abs/1706.04156v3>
