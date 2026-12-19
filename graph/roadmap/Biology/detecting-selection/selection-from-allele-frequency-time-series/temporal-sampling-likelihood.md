# Forward recursion for allele-frequency time series with absorbing transitions

In the [temporal sampling model](hmm-likelihood-for-allele-frequency-time-series.md), let $X_t$
be the population frequency of the derived allele at a diallelic locus. Take the Wright–Fisher
diffusion with selection and no mutation, with absorbing endpoints $0$ and $1$.
Write $I=[0,1]$ and let $K_\Delta$ be its Markov transition kernel for a time interval of length
$\Delta>0$. Use the complete transition law: for $x\in I$ and every Borel set $B\subseteq I$,

$$
K_\Delta(x,B)=q_0(\Delta,x)\mathbf 1_B(0)
 +\int_{B\cap(0,1)}p_\Delta(x,z)\,dz+q_1(\Delta,x)\mathbf 1_B(1).
$$

Here $p_\Delta(x,\cdot)$ is the interior density, and $q_a(\Delta,x)=K_\Delta(x,\{a\})$ for
$a=0,1$ are the probabilities of loss and fixation, respectively. From an endpoint $a$ the
transition law is the point mass at $a$.

For an integer $m\ge 1$ and times $0\le t_1<\cdots<t_m$, let $Y_k$ count the derived copies in
a sample of $n_k$ genes, where $n_k$ is a positive integer. Given the population frequencies at
these times, the counts are independent, each with law $\mathrm{Bin}(n_k,X_{t_k})$.
For observed integers $0\le y_k\le n_k$, write the sampling probability at frequency $x$ as

$$
b_k(x)=\binom{n_k}{y_k}x^{y_k}(1-x)^{n_k-y_k},\qquad 0^0=1.
$$

**Forward recursion.** Let $\pi_0$ be the law of $X_{t_1}$ before observing the first count.
In place of summing over states as in the [finite-state forward algorithm](../../../ComputerScience/machine-learning/probabilistic-graphical-models/hidden-markov-models/likelihood-eq-sum-forward.md), integrate over $I$. For each Borel $B\subseteq I$ set

$$
\begin{aligned}
\alpha_1(B)&=\int_B b_1(x)\,\pi_0(dx),\\
\alpha_{k+1}(B)&=\int_I\left(\int_B b_{k+1}(z)\,K_{t_{k+1}-t_k}(x,dz)\right)\alpha_k(dx),
\qquad 1\le k<m.
\end{aligned}
$$

Then for every $1\le k\le m$,

$$
\alpha_k(B)=\Pr(Y_1=y_1,\ldots,Y_k=y_k,\ X_{t_k}\in B).
$$

The likelihood of the entire record is $\alpha_m(I)$. These measures are not normalized by the
probability of the observed counts.

**Endpoint contributions.** Sampling multiplies the mass at each endpoint by
$b_k(0)=\mathbf 1_{\{y_k=0\}}$ or $b_k(1)=\mathbf 1_{\{y_k=n_k\}}$, respectively. A sample with
$0<y_k<n_k$ gives zero weight to paths already absorbed at $t_k$. Using only the interior
density can miss probability for a sample consisting entirely of one allele.

## Depends on

- [Hidden Markov likelihood for allele-frequency time series](hmm-likelihood-for-allele-frequency-time-series.md)
- [Selection diffusion that is Markov for a kernel family](../../population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/strong-markov-wright-fisher-with-selection/is-selection-markov.md)
- [The forward equation as an equation for measures](../../../Probability/stochastic-calculus/fokker-planck-equation/forward-equation-as-a-measure-equation.md)
- [Binomial law as a probability measure](../../../Probability/central-limit-theorems/poisson-limit-theorem/binomial-prob-measure.md)
- [Regular conditional distribution (kernel form)](../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)

## Proof depends on

- [Joint law with the past](../../population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/strong-markov-wright-fisher-with-selection/map-restrict-prod-eq-comp-prod.md)
- [Integration against a conditional distribution](../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/integral-comp-eq-integral-cond-distrib.md)
- [Integral against a point mass](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/dirac-point-evaluation.md)

## Expansion

Bound the error in the likelihood when replacing $K_\Delta$ by a numerical transition law.
For the [absorbing grid](absorbing-grid-likelihood.md), specify the jump rates and grid refinement;
for a [spectral approximation](../time-series-selection-inference-under-population-size-change/spectral-diffusion-recursion-for-sampled-allele-frequency-trajectories.md), account separately for the boundary masses in the absence of mutation.

## Sources

- E. M. Jewett, M. Steinrücken and Y. S. Song, [The Effects of Population Size Histories on Estimates of Selection Coefficients from Time-Series Genetic Data](https://europepmc.org/articles/PMC5062326), *Molecular Biology and Evolution* 33 (2016), 3002–3027, Methods, Eqs. (12)–(17) and the paragraph following (17): the joint forward law, binomial update and likelihood in density notation for a model with recurrent mutation.
- L. Zhao, X. Yue and D. Waxman, [Complete Numerical Solution of the Diffusion Equation of Random Genetic Drift](https://pmc.ncbi.nlm.nih.gov/articles/PMC3730923/), *Genetics* 194 (2013), 973–985, discussion of complete solutions before “Diffusion Equation”, Eq. (1) and the discussion after Eq. (3): the two point masses and the interior component of the diffusion law.
- A.-S. Malaspinas, O. Malaspinas, S. N. Evans and M. Slatkin, [Estimating Allele Age and Selection Coefficient from Time-Serial Data](https://pmc.ncbi.nlm.nih.gov/articles/PMC3454883/), *Genetics* 192 (2012), 599–607, Introduction and Materials and Methods, Theory, Eqs. (1)–(4): the temporal sampling model and conditional independence of the binomial observations.
- J. P. Bollback, T. L. York and R. Nielsen, Estimation of 2Nes from temporal allele frequency data, Genetics 179 (2008), 497–502, Methods. <https://doi.org/10.1534/genetics.107.085019> (not read; unverified)
- L. Zhao, M. Lascoux, A. D. J. Overall and D. Waxman, The characteristic trajectory of a fixing allele: a consequence of fictitious selection that arises from conditioning, Genetics 195 (2013), 993–1006, Appendix A. <https://doi.org/10.1534/genetics.113.156059> (not read; unverified)
