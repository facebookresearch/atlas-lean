# Diploid Li–Stephens model: collapsed forward step and imputed dosage as a posterior mean

Fix $K\ge 1$ reference haplotypes with alleles $h_i(t)\in\{0,1\}$ at sites
$t=0,\ldots,T$, where $T\ge 0$ is an integer. Write $I=\{1,\ldots,K\}$.
Under the [diploid copying prior](diploid-copying-prior.md), the two
chromosomes follow independent [Li–Stephens chains](hmm.md) started uniformly
on $I$. The hidden state $Z_t$ is their ordered pair of template indices.
For $0\le\rho\le 1$ its transition matrix on $I^2$ is stochastic, with entries

$$
P_\rho((i,j),(a,b))=\tau_\rho(i,a)\tau_\rho(j,b),\qquad
\tau_\rho(i,a)=(1-\rho)\mathbf 1_{i=a}+\rho/K.
$$

**Genotype observations.** Write $D_t(i,j)=h_i(t)+h_j(t)$ and $G_t=D_t(Z_t)$.
The panel and the set of typed sites are fixed. In place of the
[haploid allele emission](emit.md), take at each typed site a law
$e_t(\cdot\mid g)$ on $\{0,1,2\}$ for each $g\in\{0,1,2\}$, with nonnegative
entries summing to one. Conditional on the path, the calls are independent;
the call $Y_t$ has law $e_t(\cdot\mid G_t)$. Write $Y$ for the vector of
calls at the typed sites. For an observation $y$ of this vector put

$$
w_t(i,j)=\begin{cases}
e_t(y_t\mid D_t(i,j)) & \text{if site }t\text{ is typed},\\
1 & \text{if site }t\text{ is missing}.
\end{cases}
$$

Missingness is not a fourth possible call. This gives a hidden Markov model
with $K^2$ states for the genotype data conditional on the panel and typed
sites. Its joint probability for a path $z=(z_0,\ldots,z_T)$ and the data is

$$
p(z,y)=\frac{w_0(z_0)}{K^2}\prod_{u=1}^T \bigl(P_\rho(z_{u-1},z_u)\,w_u(z_u)\bigr),
\qquad L(y)=\sum_z p(z,y).
$$

**Forward step.** Start with $\alpha_0(i,j)=w_0(i,j)/K^2$. For $0\le t<T$,
put $R_t(a)=\sum_{j\in I}\alpha_t(a,j)$, $C_t(b)=\sum_{i\in I}\alpha_t(i,b)$
and $S_t=\sum_{a\in I}R_t(a)$. For every $a,b\in I$ the forward update is
$\alpha_{t+1}(a,b)=w_{t+1}(a,b)B_t(a,b)$, where

$$
\begin{aligned}
B_t(a,b)&=\sum_{i,j\in I}\alpha_t(i,j)P_\rho((i,j),(a,b))\\
&=(1-\rho)^2\alpha_t(a,b)
 +\frac{\rho(1-\rho)}{K}\bigl(R_t(a)+C_t(b)\bigr)
 +\frac{\rho^2}{K^2}S_t.
\end{aligned}
$$

With the incoming table available and each emission accessible in constant
time, [tabulating the sums once](diploid-tabulated-prediction.md) gives all
$K^2$ new entries in $O(K^2)$ arithmetic operations rather than $O(K^4)$
for the direct update.

**Imputation.** Let $t$ be untyped and $L(y)>0$. Let $\beta_t(s)$ be the
backward weight of the observations at sites $t+1,\ldots,T$ starting in
state $s$ at $t$, with $\beta_T(s)=1$. For $s\in I^2$ and $g\in\{0,1,2\}$,

$$
\begin{aligned}
\Pr(Z_t=s\mid Y=y)&=\gamma_t(s)
 =\frac{\alpha_t(s)\beta_t(s)}{\sum_{r\in I^2}\alpha_t(r)\beta_t(r)},\\
\Pr(G_t=g\mid Y=y)&=\sum_{s\in I^2:\,D_t(s)=g}\gamma_t(s).
\end{aligned}
$$

The [imputed dosage](imputed-diploid-dosage.md) is

$$
\hat d_t(y)=\mathbb E[G_t\mid Y=y]
 =\sum_{g=0}^2 g\,\Pr(G_t=g\mid Y=y)
 =\sum_{s\in I^2} D_t(s)\gamma_t(s).
$$

It minimizes $\mathbb E[(G_t-\delta(y))^2\mid Y=y]$ over real predictions
$\delta(y)$. As a [conditional mean](../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation-as-the-best-predictor/integral-sq-sub-cond-exp-le.md),
it also minimizes $\mathbb E[(G_t-\delta(Y))^2]$ over all measurable
real-valued predictors of the observed data. Values on data of probability zero do not
affect the latter risk. The dosage lies in $[0,2]$. When $K=1$ the hidden
state is always $(1,1)$ and $\hat d_t(y)=2h_1(t)$.

## Depends on

- [Li–Stephens copying transition probability](trans.md)
- [The Li–Stephens copying model](hmm.md)
- [Diploid Li–Stephens copying prior](diploid-copying-prior.md)
- [Allele dosage](../../quantitative-genetics/linear-mixed-models-and-blup/polyploid-qtl-and-genomic-regression/polyploid-haplotype-reconstruction/allele-dosage.md)
- [Hidden Markov model](../../../ComputerScience/machine-learning/probabilistic-graphical-models/hidden-markov-models/hmm.md)
- [Joint weight of a state path and the observations](../../../ComputerScience/machine-learning/probabilistic-graphical-models/hidden-markov-models/path-prob.md)
- [Likelihood of the observations](../../../ComputerScience/machine-learning/probabilistic-graphical-models/hidden-markov-models/likelihood.md)
- [Forward variables of a hidden Markov model](../../../ComputerScience/machine-learning/probabilistic-graphical-models/hidden-markov-models/forward.md)
- [Backward variables of a hidden Markov model](../../../ComputerScience/machine-learning/probabilistic-graphical-models/hidden-markov-models/backward.md)
- [Smoothed state weights](../../../ComputerScience/machine-learning/probabilistic-graphical-models/hidden-markov-models/smoothed.md)
- [Weights conditioned on an event of positive weight](../../../Probability/moments/finite-probability-moments-least-squares-and-mod/cond-weights.md)
- [Expectation under a finite weight](../../../Probability/moments/finite-probability-moments-least-squares-and-mod/expectation.md)

## Proof depends on

- [Diploid Li–Stephens copying prior](diploid-copying-prior.md)
- [Collapse of the sum over predecessor haplotypes](sum-mul-trans.md)
- [Tabulated prediction for a symmetric diploid copying table](diploid-tabulated-prediction.md)
- [The forward variables are path sums](../../../ComputerScience/machine-learning/probabilistic-graphical-models/hidden-markov-models/forward-eq.md)
- [The likelihood from the forward and backward variables](../../../ComputerScience/machine-learning/probabilistic-graphical-models/hidden-markov-models/likelihood-eq-sum-forward-mul-backward.md)
- [Forward-backward smoothing is a joint-to-likelihood ratio](../../../ComputerScience/machine-learning/probabilistic-graphical-models/hidden-markov-models/smoothed-eq.md)
- [Smoothing weights are nonnegative](../../../ComputerScience/machine-learning/probabilistic-graphical-models/hidden-markov-models/smoothed-nonneg.md)
- [Smoothed weights sum to one](../../../ComputerScience/machine-learning/probabilistic-graphical-models/hidden-markov-models/sum-smoothed.md)
- [Weight of an event under conditioned weights](../../../Probability/moments/finite-probability-moments-least-squares-and-mod/prob-cond-weights.md)
- [Additivity of event weights over the fibres of a map](../../../Probability/moments/finite-probability-moments-least-squares-and-mod/sum-prob-filter-eq.md)
- [Imputed dosage from diploid genotype probabilities](imputed-diploid-dosage.md)
- [Expectation of a constant](../../../Probability/moments/finite-probability-moments-least-squares-and-mod/expectation-const.md)
- [The mean minimizes expected squared error for finite weights](../../../Probability/statistical-estimation/bias-and-mean-squared-error-of-estimators/variance-le-expectation-sq-sub.md)
- [The conditional mean minimizes the expected squared error](../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation-as-the-best-predictor/integral-sq-sub-cond-exp-le.md)
- [Termwise comparison of finite sums](../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/sum-le-sum.md)

## Sources

- N. Li and M. Stephens, *Modeling linkage disequilibrium and identifying recombination hotspots using single-nucleotide polymorphism data*, Genetics (2003), <https://pmc.ncbi.nlm.nih.gov/articles/PMC1462870/> (the copying model) (not read; unverified).
- Y. Li, C. J. Willer, J. Ding, P. Scheet and G. R. Abecasis, [*MaCH: Using Sequence and Genotype Data to Estimate Haplotypes and Unobserved Genotypes*](https://pmc.ncbi.nlm.nih.gov/articles/PMC3175618/), Genetic Epidemiology 34 (2010), 816–834, PMC author manuscript, Appendix, “Hidden Markov Model”, “Parameter Estimation” and “Computational Efficiency”, “Transition Matrices” (joint law, implied count, transition and quadratic update; MaCH specifies a particular error law and uses one marginal table for both chromosomes).
- S. R. Browning and B. L. Browning, [*Rapid and Accurate Haplotype Phasing and Missing-Data Inference for Whole-Genome Association Studies By Use of Localized Haplotype Clustering*](https://pmc.ncbi.nlm.nih.gov/articles/PMC2265661/), American Journal of Human Genetics 81 (2007), 1084–1097, [diploid construction](https://pmc.ncbi.nlm.nih.gov/articles/PMC2265661/#SC1.2) and [forward weights and backward sampling](https://pmc.ncbi.nlm.nih.gov/articles/PMC2265661/#SC1.3) (ordered products, forward convention and unit weight for a fully missing genotype in the cluster model).
- C. Palmer and I. Pe’er, [*Bias Characterization in Probabilistic Genotype Data and Improved Signal Detection with Multiple Imputation*](https://pmc.ncbi.nlm.nih.gov/articles/PMC4910998/), PLOS Genetics 12 (2016), e1006091, Introduction and Methods, “Standard Analysis Methods”, first paragraph (posterior dosage and range).
