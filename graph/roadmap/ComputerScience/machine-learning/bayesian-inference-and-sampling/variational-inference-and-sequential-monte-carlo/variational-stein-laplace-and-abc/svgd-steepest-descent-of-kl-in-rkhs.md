# Stein variational gradient descent is steepest descent of KL in an RKHS

Within a reproducing kernel Hilbert space of vector fields, the direction of steepest descent of the Kullback-Leibler divergence under small transport perturbations is explicit, and its norm is the kernelized Stein discrepancy.

**Theorem (Liu–Wang).** Let $p$ be a positive continuously differentiable density on $\mathbb{R}^d$ with $\nabla\log p$ Lipschitz, $q$ a density with $\mathrm{KL}(q\|p)<\infty$, $E_q|\log p|<\infty$ and $E_q\|\nabla\log p\|<\infty$, and $k$ a positive definite kernel such that $k$, $\nabla_xk$ and $\nabla_x\nabla_yk$ are continuous and bounded (for example the Gaussian kernel). Let $\mathcal{H}$ be its reproducing kernel Hilbert space and $\mathcal{H}^d$ the vector fields with components in $\mathcal{H}$. Then every $\phi$ in the unit ball of $\mathcal{H}^d$ is bounded with bounded continuous gradient, with bounds uniform over the ball, so for $|\varepsilon|$ small $T_\varepsilon(x)=x+\varepsilon\phi(x)$ is a $C^1$ diffeomorphism; let $q_\varepsilon=(T_\varepsilon)_\#q$. For every such $\phi$,

$$
-\frac{d}{d\varepsilon}\mathrm{KL}(q_\varepsilon\|p)\Big|_{\varepsilon=0}=E_{x\sim q}\bigl[\nabla\log p(x)\cdot\phi(x)+\nabla\cdot\phi(x)\bigr]=\langle\phi,\phi^*\rangle_{\mathcal{H}^d},
$$

where $\phi^*(\cdot)=E_{x\sim q}[k(x,\cdot)\nabla\log p(x)+\nabla_xk(x,\cdot)]$, a Bochner integral in $\mathcal{H}^d$. If $\phi^*\ne0$, the derivative over the unit ball of $\mathcal{H}^d$ is maximized uniquely by $\phi^*/\|\phi^*\|_{\mathcal{H}^d}$, which belongs to the ball, with maximal value the kernelized Stein discrepancy $\|\phi^*\|_{\mathcal{H}^d}$; if $\phi^*=0$ (for example $q=p$), every direction has zero derivative.

Bounded kernels are needed for the optimization to range over admissible directions: with the linear kernel $k(x,y)=xy$ on $\mathbb{R}$, a standard normal target and $q=N(0,2)$, the formal maximizer is the unbounded function $-y$, while the only bounded element of that space is zero. Replacing $q$ by the empirical measure of particles in $\phi^*$ gives the Stein variational gradient descent update, which needs $\nabla\log p$ only up to the normalizing constant of $p$.

## Expansion

Use the reproducing property to bound $|\phi_i(x)|\le\|\phi_i\|_{\mathcal{H}}\sqrt{k(x,x)}$ and $|\partial_j\phi_i(x)|\le\|\phi_i\|_{\mathcal{H}}\sqrt{\partial_{x_j}\partial_{y_j}k(x,x)}$, which gives admissibility of all unit-ball directions. Write $\mathrm{KL}(q_\varepsilon\|p)=\int q\log q-E_q\log|\det(I+\varepsilon\nabla\phi)|-E_q\log p(x+\varepsilon\phi(x))$ by the change-of-variables formula, and differentiate at $\varepsilon=0$, dominating $|\nabla\log p(x+\varepsilon\phi(x))\cdot\phi(x)|$ by $\|\phi\|_\infty(\|\nabla\log p(x)\|+L|\varepsilon|\|\phi\|_\infty)$. Express $E_q[\nabla\log p\cdot\phi+\nabla\cdot\phi]=\langle\phi,\phi^*\rangle_{\mathcal{H}^d}$ by the reproducing property for function values and derivatives, and conclude by the Cauchy–Schwarz inequality in $\mathcal{H}^d$.

## Depends on

- [Finite Kullback–Leibler formula](../../mean-field-variational-inference/kl.md)

## Proof depends on

- [Finite Kullback–Leibler formula](../../mean-field-variational-inference/kl.md)

## Sources

- Q. Liu and D. Wang, *Stein variational gradient descent: a general purpose Bayesian inference algorithm*, Advances in Neural Information Processing Systems 29 (NeurIPS 2016), Section 3, [https://proceedings.neurips.cc/paper_files/paper/2016/hash/b3ba8f1bee1238a2f37603d90b58898d-Abstract.html](https://proceedings.neurips.cc/paper_files/paper/2016/hash/b3ba8f1bee1238a2f37603d90b58898d-Abstract.html).
