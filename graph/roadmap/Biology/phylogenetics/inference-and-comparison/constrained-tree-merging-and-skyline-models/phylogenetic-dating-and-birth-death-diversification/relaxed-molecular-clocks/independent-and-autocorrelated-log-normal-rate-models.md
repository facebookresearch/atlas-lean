# Independent and autocorrelated log-normal rate models

**Setting.** A rooted time tree has node ages $t_v$ and branches $b$ with time durations $\Delta t_b$. A relaxed molecular clock assigns a substitution rate $r_b > 0$ to every branch, so that the expected number of substitutions per site on $b$ is $d_b = r_b \Delta t_b$. Let $\mu > 0$ be the mean rate (for one locus) and $\sigma^2 > 0$ a dispersion parameter.

**Independent rates (IR).** The branch rates are i.i.d. log-normal with mean $\mu$:

$$\log r_b \sim \mathcal{N}\big(\log\mu - \tfrac{1}{2}\sigma^2,\ \sigma^2\big), \qquad \mathbb{E}[r_b] = \mu,\ \ \mathrm{Var}(\log r_b) = \sigma^2 .$$

**Autocorrelated rates (AR, geometric Brownian motion).** The root rate is $\mu$, and the rate at a node $v$ with parent $u$ is drawn given the parent's rate as

$$\log r_v \mid r_u \sim \mathcal{N}\big(\log r_u - \tfrac{1}{2}\sigma^2 \Delta t_{uv},\ \sigma^2 \Delta t_{uv}\big),$$

where $\Delta t_{uv} = t_u - t_v$, and the rate for a branch is "the rate at the midpoint of a branch" (Rannala and Yang, Theory, before Equation (3)).

**Proposition.**

1. Under AR, $\mathbb{E}[r_v \mid r_u] = r_u$, and the rates along any root-to-tip path form a mean-preserving geometric Brownian motion: $\mathrm{Var}(\log r_v - \log r_u) = \sigma^2 \Delta t_{uv}$.
2. Under AR, two sister lineages that split at age $t$ have $\mathrm{Var}(\log r_1 - \log r_2 \mid \text{split rate}) = 2\sigma^2 t$, which tends to $0$ as $t \to 0$; under IR the corresponding variance is $2\sigma^2$ at every time scale.
3. Under both models only the products $d_b = r_b \Delta t_b$ enter the sequence likelihood, so rates and times are not separately identifiable without a prior on times (fossil calibrations).

## Remarks

**The source's version.**

Rannala and Yang, Systematic Biology 56 (2007), Abstract: the prior on lineage-specific substitution rates comes from one of two models, one in which rates are autocorrelated between adjacent lineages (rate drift following a geometric Brownian motion model) and one in which lineages have independent rates drawn from a log-normal probability distribution.

Rannala and Yang, Systematic Biology 56 (2007), Theory, "The Bayesian Framework": the log rate drifts as a Brownian motion, so that the rate follows a geometric Brownian motion; hence, given the ancestral rate $r_A$, the rate $r$ a time $t$ later is lognormally distributed, and Kishino et al. (2001) apply a bias-correction term so that the expected rate equals the ancestral one, $E(r \mid r_A) = r_A$.

Rannala and Yang, Systematic Biology 56 (2007), Theory, after Equation (2): in the same way, with $y = \log(r)$ and $y_A = \log(r_A)$, one has $y \mid y_A \sim N(y_A - t\sigma^2/2,\ t\sigma^2)$.

Rannala and Yang, Systematic Biology 56 (2007), Theory, before Equation (3): the rate of a branch is taken to be the rate at its midpoint, which serves as an approximation of the branch's average rate over its whole length.

Rannala and Yang, Systematic Biology 56 (2007), Theory, after Equation (7): at the root, given the root rate ($\mu$), the rates of the two daughter branches are independent and lognormally distributed; and since the autocorrelation model takes the geometric Brownian motion process to be homogeneous, $\mu$ is the mean rate over the tree as well.

Rannala and Yang, Systematic Biology 56 (2007), Theory, before and after Equation (9): the log-normal density gives the $i$th branch's average rate, the parameter $\mu$ is the mean rate over all lineages, and $\sigma^2$ is the log rate's variance.

Rannala and Yang, Systematic Biology 56 (2007), Theory, after Equation (9): the parameter $\sigma^2$, however, is to be read differently in the two models: in the autocorrelated rates model, a descendant branch's rate, given an ancestral branch's rate, has a variance that changes with the time $t$ that has elapsed, whereas in the independent rates model only $\sigma^2$ determines that variance.

Rannala and Yang, Systematic Biology 56 (2007), "Bayesian Inference with Infinite Number of Sites": in the limit of infinitely many sites, the likelihood turns into a point mass, with its density at the true branch lengths.

dos Reis et al., Systematic Biology (2018), Methods, "Effect of Genome-Scale Data": divergence time estimation is an estimation problem of an unusual kind, in which times and rates cannot be identified separately, so that, as the quantity of molecular data, that is the sample size, grows without bound, the posterior uncertainty about times does not shrink to zero but tends to a limit that the uncertainties of the fossil calibrations impose (Yang and Rannala 2006; Rannala and Yang 2007).

## Sources

- M. dos Reis, G. F. Gunnell, J. Barba-Montoya, A. Wilkins, Z. Yang and A. D. Yoder, *Using phylogenomic data to explore the effects of relaxed clocks and calibration strategies on divergence time estimation: primates as a test case*, Systematic Biology (2018). <https://doi.org/10.1093/sysbio/syy001> (PMCID: PMC6005039). Methods: "Rate Prior", "MCMC and Bayesian Selection of Clock Model", "Effect of Genome-Scale Data"; Results: "Effect of Genome-Scale Data" (Figure 6); Discussion: "Clock Model".
- B. Rannala and Z. Yang, *Inferring speciation times under an episodic molecular clock*, Systematic Biology 56(3) (2007), 453–466, <https://doi.org/10.1080/10635150701420643>; author copy <https://www.rannala.org/reprints/2007/Rannala2007.pdf>. Abstract; Theory, "The Bayesian Framework" and Equations (2)–(9); "Bayesian Inference with Infinite Number of Sites".
