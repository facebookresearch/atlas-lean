# Genic selection breaks the uncorrelated-increment hypothesis of the drift model

Consider one biallelic locus and haploid Wright–Fisher reproduction with genic selection: a population with allele frequency $p$ produces the next generation's frequency $\mathrm{Bin}(M,\varphi_s(p))/M$, where $M\ge1$ is the number of gene copies, $s>-1$ is the selection coefficient and

$$\varphi_s(p)=\frac{(1+s)p}{1+sp}.$$

Take two consecutive edges root $\to X\to A$ of a population tree, each consisting of one generation of this update with fresh randomness, and a deterministic root frequency $r=p_0\in[0,1]$. Let $\delta_1=p_X-r$ and $\delta_2=p_A-p_X$ be the drift increments along the two edges. Then

$$\mathbb E[\delta_1\delta_2]=\mathbb E\!\left[(p_X-r)\,\frac{s\,p_X(1-p_X)}{1+s\,p_X}\right].$$

For $s=0$ this is $0$, as the [admixture-graph drift model](../../f-statistics/patterson-s-f-statistics/drift-model.md) requires. For $M=2$, $r=\frac14$ and $s=\frac1{10}$,

$$\mathbb E[\delta_1\delta_2]=\frac{55}{23534}\ne0,\qquad \operatorname{Cov}(\delta_1,\delta_2)=\frac{1045}{482447}\ne0 .$$

Hence, under selection, the drift increments of distinct edges can be correlated, and for these parameters the hypothesis $\int\delta_e\delta_f\,d\mu=0$ ($e\ne f$) of the drift model fails, whereas [neutral Wright–Fisher on an admixture graph realizes the drift model](neutral-wright-fisher-on-an-admixture-graph-real.md). Quantitative bias laws for $f_3$- and $f_4$-statistics under weak or linked selection are outside this statement.

## Depends on

- [One generation of haploid selection with relative fitnesses $1+s$ and $1$](../../../population-genetics/selection-theorems-and-social-evolution/natural-selection-fisher-s-theorem-and-the-price/select.md)
- [Binomial law of the allele count](../../../../Probability/central-limit-theorems/poisson-limit-theorem/binomial-prob-measure.md)
- [Admixture-graph drift model](../../f-statistics/patterson-s-f-statistics/drift-model.md)

## Proof depends on

- [Conditional expectation of a function of a finite-valued count](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/cond-exp-comp-eq-sum.md)
- [Unbiasedness of the binomial sample frequency](../../f-statistics/abba-baba-test-and-f-statistic-estimators/integral-div-of-has-law-binomial.md)
- [Orthogonality of the conditional-expectation residual](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation-as-the-best-predictor/integral-sub-cond-exp-mul-eq-zero.md)
- [Orthogonality of square-integrable martingale increments](../../../../Probability/martingales/square-integrable-martingales/integral-sub-mul-eq-zero.md)
- [A pulse followed by binomial resampling realizes the drift model](neutral-wright-fisher-on-an-admixture-graph-real.md)
- [Martingale problem for the Wright–Fisher diffusion](../../../population-genetics/diffusion-theory/fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md), for a diffusion-scale analogue of the computation

## Expansion

A full proof page must establish the following.

- The conditional mean $\mathbb E[p_A\mid p_X]=\varphi_s(p_X)$, the drift $\varphi_s(x)-x=s\,x(1-x)/(1+sx)$ for $x\in[0,1]$, and the martingale property of the frequency process under neutral updates with fresh randomness.
- The exact cross moment and covariance at $M=2$, $r=\frac14$ and $s=\frac1{10}$, with increment means $\mathbb E\delta_1=\frac3{164}$ and $\mathbb E\delta_2=\frac{110}{11767}$.
- The dependence on the root: at $M=2$ and $r=\frac12$, the uncentred cross moment vanishes for every $s>-1$, but the covariance is $-\frac{55}{194481}$ at $s=\frac1{10}$.

## Sources

- B. M. Peter, *Admixture, population structure, and F-statistics*, Genetics 202(4) (2016), 1485–1501, doi:10.1534/genetics.115.183913, <https://pmc.ncbi.nlm.nih.gov/articles/PMC4905545/> (background: orthogonality of drift on distinct edges holds for any model in which the expected allele frequency is the current one and increments are independent). The exact example is a local computation in rational arithmetic.
