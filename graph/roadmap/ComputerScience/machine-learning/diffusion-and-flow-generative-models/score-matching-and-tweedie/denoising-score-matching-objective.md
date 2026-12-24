# Denoising score matching objective

Let $d \ge 1$ be an integer and $q_0$ a probability measure on $\mathbb{R}^d$. Fix a noise
level $\sigma > 0$ and a Markov kernel $\kappa$ on $\mathbb{R}^d$. Let $q_t(y \mid x)$ be a
real-valued function of $t \in \mathbb{R}$ and $x,y \in \mathbb{R}^d$. For every $x$, suppose
$\kappa(x,dy) = q_\sigma(y \mid x)\,dy$, where $dy$ is Lebesgue measure and
$y \mapsto q_\sigma(y \mid x)$ is strictly positive and $C^1$. These conditions apply at
the chosen noise level. Write $q_0 \otimes \kappa$ for the joint law of a clean observation
$X \sim q_0$ and a corrupted observation $Y$ drawn from $\kappa(X,\cdot)$.

For a measurable score field $s_\theta : \mathbb{R}^d \to \mathbb{R}^d$ at a fixed parameter
$\theta$, the **denoising score matching objective** is

$$
J_{\mathrm{DSM}}(\theta) = \frac12 \mathbb{E}_{(X,Y) \sim q_0 \otimes \kappa}
\left[\left\|s_\theta(Y) - \left.\nabla_y \log q_\sigma(y \mid X)\right|_{y=Y}\right\|_2^2\right].
$$

The target is the conditional score in the corrupted variable alone. The loss uses no
derivative of $s_\theta$, in particular no Jacobian trace or second derivative. The
expectation is nonnegative and may be infinite. The clean law needs no density: it may
be discrete or supported on a lower-dimensional manifold. The hypotheses record the
setting; the value itself depends only on the joint law, the conditional density at
level $\sigma$ and $s_\theta$.

## Background

- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md): apply it to the conditional density with $x$ fixed.
- [Score and optimal denoiser for Gaussian data](../gaussian-data-score-and-denoiser.md): see part (b) with $\mu=x$ and $\Sigma=0$ for the conditional score $-(y-x)/\sigma^2$ of the isotropic Gaussian kernel with mean $x$ and variance $\sigma^2$ in each direction.
- [Explicit and implicit score matching objectives](explicit-and-implicit-score-matching-objectives.md): the Jacobian trace in the implicit objective.
- [Vincent's denoising score matching equivalence theorem](vincent-denoising-score-matching-equivalence.md): the corrupted marginal $q_\sigma(y)=\int q_\sigma(y\mid x)\,dq_0(x)$ and the additional hypotheses for comparing the two losses.

## Sources

- P. Vincent, [*A Connection Between Score Matching and Denoising Autoencoders*](https://www.iro.umontreal.ca/~vincentp/Publications/DenoisingScoreMatching_NeuralComp2011.pdf), *Neural Computation* 23(7) (2011), 1661–1674, [doi:10.1162/NECO_a_00142](https://doi.org/10.1162/NECO_a_00142). The notation table on p. 1663 uses an empirical clean law and isotropic Gaussian noise. Section 4.2, p. 1667, gives the objective in (4.3) and the Gaussian score in (4.4). The arbitrary clean law, positive $C^1$ conditional densities, measurable score field and extended expectation are conventions of this definition.
