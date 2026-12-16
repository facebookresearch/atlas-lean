# The normalizing constant is at most the prior mass

Let $\Theta$ be a measurable space
with a measure $\nu$, $\pi_0 : \Theta \to [0, \infty]$ a prior density with respect to $\nu$,
and let each $\theta \in \Theta$ determine Poisson NMF parameters. For every count matrix $X$ and
every power $\xi \in [0, 1]$, the normalizing constant of the power posterior satisfies
$Z_\xi(X) = \int_\Theta p(X \mid \theta)^\xi \, \pi_0(\theta) \, d\nu(\theta) \le
\int_\Theta \pi_0 \, d\nu$, since the likelihood $p(X \mid \theta)$ is at most $1$. So
$Z_\xi(X) < \infty$ when the prior has finite mass.
