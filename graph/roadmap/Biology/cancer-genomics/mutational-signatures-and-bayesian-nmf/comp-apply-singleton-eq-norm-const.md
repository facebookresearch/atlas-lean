# The evidence of the Poisson NMF model

Let $\Theta$ be a measurable space with a measure
$\nu$, $\pi_0 : \Theta \to [0, \infty]$ a measurable prior density with respect to $\nu$, and
$\mathrm{par}$ a measurable map giving each $\theta \in \Theta$ its Poisson NMF parameters. Let
$\kappa$ be the likelihood kernel $\theta \mapsto P_{\mathrm{par}(\theta)}$, the Poisson NMF
model, and $\kappa \circ (\pi_0 \nu)$ the marginal law of the data under the prior
$\pi_0 \nu$. For every count matrix $X$, its evidence (marginal likelihood) is the normalizing
constant of the power posterior with power $\xi = 1$:

$$(\kappa \circ (\pi_0 \nu))(\{X\}) = Z_{\xi = 1}(X)
  = \int_\Theta p(X \mid \theta) \, \pi_0(\theta) \, d\nu(\theta).$$
