# Srinivasan-Laughlin-Dubs predictive coding by retinal lateral inhibition

In a retina facing stationary Gaussian images with receptor noise, the best linear center-surround operator subtracts the least-squares prediction of each receptor from its neighbours; it widens and weakens as the signal-to-noise ratio falls.

Let the receptor signals be $s_i = x_i + n_i$, $i \in \mathbb{Z}^2$, where $x$ is a stationary zero-mean Gaussian image with autocorrelation $R(i - j) = \mathbb{E}[x_i x_j]$ and $n$ is independent white noise of variance $\sigma^2 > 0$. Let the interneuron output be $o_i = s_i - \sum_{j \ne i} a_j s_{i+j}$ for weights $a$ chosen to minimize $\mathbb{E}[(x_i - \sum_{j \ne i} a_j s_{i+j})^2]$.

**Theorem (Srinivasan, Laughlin and Dubs, 1982).** Under the hypotheses above, the optimal weights solve the Wiener-Hopf normal equations

$$
\sum_{j \ne 0} a_j \big(R(j - k) + \sigma^2 \delta_{jk}\big) = R(k) \qquad (k \ne 0) ,
$$

so the surround is the minimum-mean-square predictor of the centre signal; for exponentially decaying $R$ the solution is explicit, the surround weights decrease in amplitude and broaden in extent as the signal-to-noise ratio $R(0)/\sigma^2$ decreases, matching the light-adaptation changes of lateral inhibition.

## Depends on

None.

## Proof depends on

- [Bayes' theorem for a linear-Gaussian observation](../../../../Probability/distributions/continuous/gaussian-conditioning/cond-distrib-linear-add-of-indep-fun.md)
- [Mutual information of a linear Gaussian sensory channel with input and output noise](../efficient-coding-and-redundancy-reduction/gaussian-linear-channel-mutual-information.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Linear prediction of a receptor value from its neighbours and the Wiener-Hopf equations.
2. Explicit optimal weights for exponential autocorrelation with additive noise.
3. Dependence of the surround on the signal-to-noise ratio.

## Sources

- [M. V. Srinivasan, S. B. Laughlin and A. Dubs, *Predictive coding: a fresh view of inhibition in the retina*, Proc. R. Soc. Lond. B 216 (1982), 427-459](https://doi.org/10.1098/rspb.1982.0085)
