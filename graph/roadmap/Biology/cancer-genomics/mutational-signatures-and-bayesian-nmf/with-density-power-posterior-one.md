# The power posterior at power one is the Bayes posterior

Let $\Theta$ be a measurable
space with a measure $\nu$, $\pi_0 : \Theta \to [0, \infty]$ a measurable prior density with
respect to $\nu$, and $\mathrm{par}$ a measurable map giving each $\theta \in \Theta$ its Poisson
NMF parameters. For every count matrix $X$, the measure with density
$\pi_{\xi = 1}(\cdot \mid X)$ with respect to $\nu$, the power posterior with power $1$, is the
Bayes posterior after observing $X$ for the prior $\pi_0 \nu$ and the
likelihood kernel $\theta \mapsto P_{\mathrm{par}(\theta)}$, the Poisson NMF model: the prior
reweighted by $\theta \mapsto P_{\mathrm{par}(\theta)}(\{X\})$ and divided by the evidence of
$X$, the inverse taken in $[0, \infty]$. This theorem proves only this equality of measures, for
every $X$, zero evidence included.
