# Laplace approximation to variational free energy and optimal posterior covariance

Under a second-order Taylor expansion of the log-joint density around the mean of a Gaussian recognition density, minimizing the Laplace variational free energy over positive definite covariances yields the inverse negative Hessian uniquely.

**Theorem.** Let $p(y, x)$ be a $C^2$ positive joint density on $x \in \mathbb{R}^d$ ($d \ge 1$), and consider Gaussian recognition densities $q(x) = \mathcal{N}(x; \mu, C)$ with $\mu \in \mathbb{R}^d$ and $C \in \mathrm{Sym}_d^+(\mathbb{R})$. Let $H(\mu) = \nabla_x^2 \ln p(y, x)\big|_{x=\mu}$ denote the log-joint Hessian, and approximate $\ln p(y, x)$ by its quadratic Taylor polynomial around $\mu$.

1. The resulting *Laplace variational free energy* is

    $$
    F_{\mathrm{Lap}}(\mu, C; y) = -\ln p(y, \mu) - \frac{1}{2}\operatorname{tr}\bigl(H(\mu) C\bigr) - \frac{1}{2}\ln\det(2\pi e\, C).
    $$

2. Whenever $-H(\mu) \succ 0$ is strictly positive definite, $C \mapsto F_{\mathrm{Lap}}(\mu, C; y)$ is strictly convex on $\mathrm{Sym}_d^+(\mathbb{R})$ and attains its unique global minimum at

    $$
    C^*(\mu) = \bigl(-H(\mu)\bigr)^{-1},
    $$

    yielding the reduced Laplace free energy

    $$
    F_{\mathrm{Lap}}^*(\mu; y) = -\ln p(y, \mu) + \frac{1}{2}\ln\det\bigl(-H(\mu)\bigr) - \frac{d}{2}\ln(2\pi).
    $$

**Derivation.** Taking expectations under $q = \mathcal{N}(\mu, C)$ cancels the linear Taylor term $\mathbb{E}_q[(x - \mu)^\top\nabla\ln p] = 0$, evaluates the quadratic expectation to $\frac{1}{2}\operatorname{tr}(H(\mu)C)$, and evaluates the $d$-dimensional Gaussian entropy by orthogonally diagonalizing $C = Q\Lambda Q^\top$ into $d$ independent scalar centered Gaussians of variances $\lambda_j > 0$, summing the scalar Gaussian entropies $\frac{1}{2}\ln(2\pi e\lambda_j)$ to $\frac{1}{2}\ln\det(2\pi e\, C)$. Since $-\ln\det C$ is strictly convex on $\mathrm{Sym}_d^+(\mathbb{R})$, setting $\nabla_C F_{\mathrm{Lap}} = -\frac{1}{2}(H(\mu) + C^{-1}) = 0$ gives $C^* = (-H(\mu))^{-1}$; substituting $\operatorname{tr}(-H C^*) = d$ cancels the $\frac{d}{2}\ln e$ term.

## Depends on

- [Hierarchical Gaussian generative model for cortical predictive coding](hierarchical-gaussian-generative-model.md)
- [Variational free energy as an upper bound on surprise](../../../../neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/free-energy-principle/variational-free-energy-bound-on-surprise.md)
- [Differential entropy of a centred normal law](../../../../../../InformationTheory/entropy-and-mutual-information/gaussian-entropy/gauss-entropy-eq.md)

## Proof depends on

- [Hierarchical Gaussian generative model for cortical predictive coding](hierarchical-gaussian-generative-model.md)
- [Variational free energy as an upper bound on surprise](../../../../neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/free-energy-principle/variational-free-energy-bound-on-surprise.md)
- [Differential entropy of a centred normal law](../../../../../../InformationTheory/entropy-and-mutual-information/gaussian-entropy/gauss-entropy-eq.md)

## Sources

- K. Friston, J. Mattout, N. Trujillo-Barreto, J. Ashburner, and W. Penny, "Variational free energy and the Laplace approximation," *NeuroImage* 34(1) (2007), 220–234, §2. <https://doi.org/10.1016/j.neuroimage.2006.08.035>
- R. Bogacz, "A tutorial on the free-energy framework for modelling perception and learning," *Journal of Mathematical Psychology* 76 (2017), 198–211. <https://doi.org/10.1016/j.jmp.2015.11.003>
