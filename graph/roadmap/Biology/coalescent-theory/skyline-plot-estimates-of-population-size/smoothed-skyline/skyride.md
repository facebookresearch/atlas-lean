# Time-aware smoothing in the Bayesian skyride

In the Bayesian skyride of Minin, Bloomquist and Suchard (2008), the effective
population size is constant on each intercoalescent interval. For a sample of
size $n\ge 2$, index these intervals by $k=2,\ldots,n$. Write $\theta_k>0$
for the size on interval $k$ and $\gamma_k=\log\theta_k$ for its logarithm
(equation (6)).

A Gaussian Markov random field prior on $\gamma=(\gamma_2,\ldots,\gamma_n)$
penalizes differences between adjacent log sizes. The penalty depends on an
overall precision $\tau$ and the distances $\delta_k$ between adjacent sites
(equation (8)). In the time-aware prior these are the distances between the
midpoints of consecutive intervals (equation (9)). A given nonzero change in
log size carries a greater penalty between two short intervals than between
two long ones. The precision has a gamma prior (equation (10)); the authors use
$\alpha=\beta=0.001$ for its two parameters in their examples.

## Depends on

- [Classical, generalized and heterochronous skyline estimates](../grouped-skyline-and-bayesian-skyline.md)
- [Log-likelihood of one coalescent interval in the skyline model](../skyline-log-lik.md)

## Expansion

1. Specify the weight of each adjacent difference as a function of midpoint distance and the precision factor in the prior, for comparison with the [uniform first-order random-walk prior](../../../../Probability/linear-models-multivariate/gaussian-graphical-models/random-walk-prior-density.md).
2. Specify the gamma parameter convention and the joint posterior for a given genealogy.
3. State the conditions for posterior propriety and the limits of the interval estimates as $\tau$ tends to zero or infinity for this time-aware prior.

## Sources

- V. N. Minin, E. W. Bloomquist and M. A. Suchard, Smooth skyride through a rough skyline: Bayesian coalescent-based inference of population dynamics, Mol. Biol. Evol. 25 (2008), 1459–1471, section "Temporally smoothed piecewise demographic model", equations (6)–(10). <https://doi.org/10.1093/molbev/msn090>
