# Variance of a sample after one generation of neutral drift

A population of $M$ gene copies produces a new generation, then an observer records $n$ copies of that generation. The variance in the recorded frequency has two terms, only one of which disappears as the observer counts more copies.

Let $N,n$ be positive integers. A diploid population of $N$ individuals has $M=2N$ gene copies at one biallelic locus. Fix the initial count $i\in\{0,\ldots,M\}$ and put $p=i/M$. Let $X$ be the descendant count after one neutral Wright–Fisher step, so $X\sim\mathrm{Bin}(M,p)$. Given $X=j$, observe $n$ independent copies *with replacement* from that generation: $Y\mid X=j\sim\mathrm{Bin}(n,j/M)$. For the resulting joint law, with initial state fixed,

$$
\operatorname{Var}(Y/n)=p(1-p)\left[\frac1M+\frac{1-1/M}{n}\right].
$$

## Why the two terms differ

Conditional on $X$, the mean is $X/M$ and the variance is $(X/M)(1-X/M)/n$. The variance of the conditional mean is $p(1-p)/M$. The mean of the conditional variance is $(1-1/M)p(1-p)/n$, by one-step heterozygosity decay. Adding gives the formula. At $p=0$ or $1$ both terms vanish. At $n=1$ the observation is just a Bernoulli variable of parameter $p$; further observations of the same generation do not make its biological variance disappear.

Take $M=n=4$, $i=2$. With replacement the terms are $1/16$ and $3/64$, giving $7/64$. If instead the observer takes a census without replacement, then $Y=X$ and the variance is only $1/16$. The second calculation changes the observation law, not the inheritance model.

## Depends on

- [Neutral Wright–Fisher transition matrix](../../genetic-drift-and-discrete-models/wright-fisher-markov-chain/wright-fisher.md)
- [Allele frequency of a Wright–Fisher state](../../genetic-drift-and-discrete-models/wright-fisher-markov-chain/coe-z.md)
- [Binomial count from independent equal-probability draws](../../../../Probability/distributions/discrete/poisson-binomial-distribution/poisson-binomial-law/poisson-binomial-pmf-const.md)
- [Variance under a finite weight](../../../../Probability/moments/finite-probability-moments-least-squares-and-mod/variance.md)

## Proof depends on

- [Wright–Fisher rows are binomial laws](../../genetic-drift-and-discrete-models/wright-fisher-markov-chain/wright-fisher-prob-eq-binomial.md)
- [Allele frequency of a Wright–Fisher state](../../genetic-drift-and-discrete-models/wright-fisher-markov-chain/coe-z.md)
- [Neutral Wright–Fisher transition matrix](../../genetic-drift-and-discrete-models/wright-fisher-markov-chain/wright-fisher.md)
- [Binomial count from independent equal-probability draws](../../../../Probability/distributions/discrete/poisson-binomial-distribution/poisson-binomial-law/poisson-binomial-pmf-const.md)
- [Additivity of finite expectation](../../../../Probability/distributions/discrete/expectation-under-a-probability-mass-function/expect-add.md), applied to the $n$ observation indicators to obtain their conditional mean
- [Variance under a finite weight](../../../../Probability/moments/finite-probability-moments-least-squares-and-mod/variance.md)
- [Variance of a binomial random variable](../../../../Probability/distributions/discrete/binomial-distribution/variance-of-has-law-binomial.md)
- [One-step decay of heterozygosity](../../genetic-drift-and-discrete-models/wright-fisher-markov-chain/sum-prob-mul-heterozygosity.md)

## Sources

- [Á. Jónás et al., *Genetics* 204 (2016), 723–735, “Correction for two-step sampling,” equation 6](https://academic.oup.com/genetics/article/204/2/723/6046869). Their two successive binomial draws give variance $p(1-p)C_0$ with $C_0=1/(2S_0)+1/R_0-1/(2S_0R_0)$. Set $S_0=N$ and $R_0=n$, so the first draw has size $2S_0=2N=M$. The paper's first count is a sample, not reproduction; the neutral Wright–Fisher row has the same binomial count law at this size.
- [Graham Coop, *Population and Quantitative Genetics*, August 2020](https://www.zoology.ubc.ca/~whitlock/bio434/popgen_notes.pdf): §4.1, equations 4.1–4.2 (the reproduction step); Appendix A.2, equations A.22 and A.26–A.29 (variance, conditioning and binomial moments).
