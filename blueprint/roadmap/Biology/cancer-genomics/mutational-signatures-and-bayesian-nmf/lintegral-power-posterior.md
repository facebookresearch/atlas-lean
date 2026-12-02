# The power posterior has integral one

Let $\Theta$ be a measurable space with a measure
$\nu$, $\pi_0 : \Theta \to [0, \infty]$ a prior density with respect to $\nu$, and let each
$\theta \in \Theta$ determine Poisson NMF parameters, through an arbitrary map. For a count
matrix $X$ and a power $\xi \in [0, 1]$ whose normalizing constant satisfies
$0 < Z_\xi(X) < \infty$, the power posterior integrates to one:
$\int_\Theta \pi_\xi(\theta \mid X) \, d\nu(\theta) = 1$, where the integrals, here and in
$Z_\xi(X)$, are Lebesgue integrals of $[0, \infty]$-valued functions, lower integrals for
non-measurable ones. This theorem proves only this integral identity, for an arbitrary map to
the parameters; it does not assert that $\pi_\xi(\cdot \mid X)$ is measurable, so it does not by
itself make $\pi_\xi(\cdot \mid X)$ a probability density.
