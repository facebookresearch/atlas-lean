# Skygrid multilocus coalescent model

**Data and grid.** Let $\mathbf g = (g_1, \dots, g_J)$ be genealogies of $J$ unlinked loci sampled from one population with effective population size trajectory $N_e(t)$, $t$ measured backward from the most recent sample. Fix a cutoff $T > 0$ and $M$ grid points $0 < x_1 < \dots < x_M = T$ (equally spaced in the basic form). The effective population size is piecewise constant, changing only at grid points:

$$N_e(t) = e^{\gamma_k} \ \text{ for } t \in (x_{k-1}, x_k], \quad k = 1, \dots, M, \qquad N_e(t) = e^{\gamma_{M+1}} \ \text{ for } t > x_M,$$

with $x_0 = 0$ and log-sizes $\boldsymbol\gamma = (\gamma_1, \dots, \gamma_{M+1})$.

**Likelihood.** Split each genealogy at grid points and at its sampling and coalescent times into intervals on which $N_e$ and the number $n$ of lineages are constant. An interval of length $\Delta$ with $n$ lineages, ending in a coalescence ($\delta = 1$) or not ($\delta = 0$), contributes

$$\Bigl(\frac{\binom n2}{N_e}\Bigr)^{\delta} \exp\Bigl(-\binom n2 \frac{\Delta}{N_e}\Bigr),$$

and the likelihood of $\mathbf g$ is the product over intervals and over loci.

**Prior and posterior.** The prior on $\boldsymbol\gamma$ is the first-order Gaussian Markov random field with precision $\tau$,

$$p(\boldsymbol\gamma \mid \tau) \propto \tau^{M/2} \exp\Bigl(-\frac\tau2 \sum_{k=1}^{M} (\gamma_{k+1} - \gamma_k)^2\Bigr),$$

and $\tau$ has a gamma prior with shape $a > 0$ and rate $b > 0$. The posterior density of $(\boldsymbol\gamma, \tau)$ given $\mathbf g$ is proportional to the product of the multilocus likelihood, $p(\boldsymbol\gamma \mid \tau)$ and the gamma density of $\tau$.

## Remarks

Gill, Lemey, Faria, Rambaut, Shapiro and Suchard estimate the effective population size "as a piecewise constant function that changes values at pre-specified times called grid points", constant between grid points and beyond the cutoff, and "assume a priori that the genealogies are independent given" the trajectory; the interval factor is their likelihood of an interval, after Griffiths and Tavaré (1994) (New Approaches; Materials and Methods, Eqs. (6)–(12)). The GMRF prior "posits that differences between adjacent elements of" $\boldsymbol\gamma$ "are normally distributed with mean" $0$ and precision $\tau$ (Eqs. (13)–(15)); they write it with a square matrix "with entries" given in the text (Eq. (14)), as $\tau^{M/2}\exp(-\frac\tau2\boldsymbol\gamma^{\mathsf T}Q\boldsymbol\gamma)$, stated in [matrix form of the first-order random-walk prior](../../../Probability/linear-models-multivariate/gaussian-graphical-models/random-walk-prior-density-eq-lap-matrix.md), and the posterior is their Eq. (16).

They note that "the GMRF prior does not inform the overall level of the estimated effective population size, just the smoothness of the trajectory" (see [the first-order random-walk prior ignores the overall level](../../../Probability/linear-models-multivariate/gaussian-graphical-models/random-walk-prior-density-add-const.md)), the smoothness being determined by $\tau$, and choose for $\tau$ a relatively uninformative gamma prior with "a prior mean of 1 and variance of 1,000" (Materials and Methods, after Eq. (16)); their sensitivity analysis varies one of its two parameters over $0.001, 0.002, 0.005, 0.01, 0.1$, which gives prior means $1, 2, 5, 10, 100$ (Results). Their block-updating sampler proposes $\boldsymbol\gamma$ from a Gaussian approximation of its full conditional density, centred at a point "obtained iteratively by the Newton–Raphson method" (Eqs. (17)–(23)). Jointly with sequence data, the genealogies are latent and "the coalescent acts as a prior for the genealogies" (Eq. (24)).

They write the likelihood with the number of coalescent events and "appropriate constants" of each interval, rewrite it in terms of $\boldsymbol\gamma$ and multiply over the genealogies (Eqs. (8)–(12)); this grouped form, $\sum_k (-c_k\gamma_k - \beta_k e^{-\gamma_k})$ up to constants, is stated in [the skygrid likelihood grouped by grid cell](likelihood-eq-coal-constant-mul-exp.md) and [the skygrid log-likelihood grouped by grid cell](log-likelihood-eq-add-sum.md), and its joint concavity, which they do not state, in [joint concavity of the skygrid log-likelihood](concave-on-log-likelihood.md).

## Expansion

The interval factor is the density (or survival probability) of an exponential waiting time with rate $\binom n2/N_e$. Writing $N_e = e^{\gamma_k}$ turns each factor into $\exp(-\delta\gamma_k - \binom n2 \Delta e^{-\gamma_k})$ up to the constant $\binom n2^{\delta}$, which is linear plus convex in $-\gamma_k$; products over loci simply add the counts $c_k$ and exposures $\beta_k$.

The following is derived here, not stated in the source. The second derivative of the grouped log-likelihood in $\gamma_k$ is $-\beta_k e^{-\gamma_k} \le 0$, so it is concave in each $\gamma_k$. Since the matrix $Q$ of their Eq. (14) has $Q\mathbf 1 = 0$, the prior is improper in the overall level of $\boldsymbol\gamma$ (see [the first-order random-walk prior is improper](../../../Probability/linear-models-multivariate/gaussian-graphical-models/not-integrable-random-walk-prior-density.md)). A gamma prior with mean $1$ and variance $1{,}000$ has shape and rate $0.001$.

## Sources

- M. S. Gill, P. Lemey, N. R. Faria, A. Rambaut, B. Shapiro and M. A. Suchard, *Improving Bayesian population dynamics inference: a coalescent-based model for multiple loci*, Mol. Biol. Evol. 30 (2013), 713–724, <https://doi.org/10.1093/molbev/mss265>, PMCID PMC3563973 (Materials and Methods: piecewise constant demographic model, equations (6)–(12); GMRF prior, equations (13)–(15); posterior, equations (16) and (24)).
- R. C. Griffiths and S. Tavaré, *Sampling theory for neutral alleles in a varying environment*, Philos. Trans. R. Soc. Lond. B 344 (1994), 403–410, <https://doi.org/10.1098/rstb.1994.0079>.
