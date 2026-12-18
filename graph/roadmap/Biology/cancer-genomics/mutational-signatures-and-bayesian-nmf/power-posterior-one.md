# At power one the power posterior is the standard posterior formula

Let $\Theta$ be a
measurable space with a measure $\nu$, $\pi_0 : \Theta \to [0, \infty]$ a prior density with
respect to $\nu$, and let each $\theta \in \Theta$ determine Poisson NMF parameters. For every
count matrix $X$, the power posterior with power $\xi = 1$ is the quotient of the standard
posterior,

$$\pi_{\xi = 1}(\theta \mid X) = \frac{p(X \mid \theta) \, \pi_0(\theta)}{Z(X)}, \qquad
  Z(X) = \int_\Theta p(X \mid \theta') \, \pi_0(\theta') \, d\nu(\theta'),$$

with $p(X \mid \theta)$ the Poisson NMF likelihood and the quotient taken in $[0, \infty]$
($a / 0 = \infty$ for $a \ne 0$, $0 / 0 = 0$, $a / \infty = 0$). This theorem proves only this
identity of functions, for every $X$, zero evidence $Z(X) = 0$ included; it does not assert that
the quotient is a posterior density.
