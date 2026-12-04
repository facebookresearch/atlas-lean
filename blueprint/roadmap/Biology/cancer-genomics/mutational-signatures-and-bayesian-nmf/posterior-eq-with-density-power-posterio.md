# Bayes' rule for the Poisson NMF model

Let $\Theta$ be a nonempty standard Borel space
with a measure $\nu$, $\pi_0 : \Theta \to [0, \infty]$ a measurable density with respect to
$\nu$ of finite total mass, and $\mathrm{par}$ a measurable map giving each $\theta \in \Theta$
its Poisson NMF parameters. Let $\kappa$ be the likelihood kernel
$\theta \mapsto P_{\mathrm{par}(\theta)}$, the Poisson NMF model, and $\kappa^\dagger$ Mathlib's
posterior kernel of $\kappa$ for the prior $\pi_0 \nu$. For every count matrix $X$ whose
evidence $Z_{\xi = 1}(X) = \int_\Theta p(X \mid \theta) \, \pi_0(\theta) \, d\nu(\theta)$ is
nonzero, $\kappa^\dagger(X)$ is the measure with density $\pi_{\xi = 1}(\cdot \mid X)$ with
respect to $\nu$, the power posterior with power $1$.
