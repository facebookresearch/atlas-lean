# Rao–Blackwellized exposure effect under randomized instrument selection

**Setting.** For one SNP, let $\hat\beta_X$ and $Z$ be random variables on one probability space, with $\hat\beta_X\sim N(\beta_X,\sigma_X^2)$ the exposure GWAS estimate, with known $\sigma_X>0$, and $Z\sim N(0,\eta^2)$ pseudo-noise with $\eta>0$, independent of $\hat\beta_X$. Select the SNP when, for a cutoff $\lambda\ge0$,

$$\Bigl|\frac{\hat\beta_X}{\sigma_X}+Z\Bigr|>\lambda .$$

**Rao–Blackwellized estimate.** With $\phi,\Phi$ the standard normal density and distribution function and

$$A_{\pm}=-\frac{\hat\beta_X}{\sigma_X\eta}\pm\frac{\lambda}{\eta},$$

the estimator

$$\hat\beta_{X,RB}=\hat\beta_X-\frac{\sigma_X}{\eta}\cdot\frac{\phi(A_{+})-\phi(A_{-})}{1-\Phi(A_{+})+\Phi(A_{-})}$$

is unbiased for $\beta_X$ conditional on selection. Its denominator $1-\Phi(A_{+})+\Phi(A_{-})$ equals, for every real $x$, the $N(0,\eta^2)$ probability of $\{z:|x/\sigma_X+z|>\lambda\}$. The variance estimate

$$\hat\sigma^2_{X,RB}=\sigma_X^2\left[1-\frac{1}{\eta^2}\cdot\frac{A_{+}\phi(A_{+})-A_{-}\phi(A_{-})}{1-\Phi(A_{+})+\Phi(A_{-})}+\frac{1}{\eta^2}\left(\frac{\phi(A_{+})-\phi(A_{-})}{1-\Phi(A_{+})+\Phi(A_{-})}\right)^2\right]$$

has conditional expectation given selection equal to the conditional variance of $\hat\beta_{X,RB}$ given selection.

## Remarks

The source's claims beyond the statement above. Xie et al., Section 2: "The selected IV-exposure associations tend to overestimate the underlying true association effects …". Xie et al., Section 3.2: "We recommend using η = 0.5 as a default value (Ma, Wang, and Wu 2023)."

## Expansion

The randomized event depends on the data only through $\hat\beta_{Xj}+\sigma_{Xj}Z_j$. Conditioning on selection, $\hat\beta_{Xj}-\sigma_{Xj}Z_j/\eta^2$ (suitably scaled) is independent of the selection statistic, so it stays unbiased; Rao–Blackwellizing it, i.e. taking its conditional expectation given $\hat\beta_{Xj}$ and the selection event, removes the added noise and gives the closed form above as a truncated-normal mean correction. The correction is negligible for strong instruments far from the cutoff, which are selected with probability close to one, and acts mainly on SNPs near $\lambda$.

## Sources

- Z. Xie, W. Zhang, J. Wang, C. Wu, "Winner's Curse Free Robust Mendelian Randomization with Summary Data", *Journal of the American Statistical Association* (2026), Section 2 (winner's curse bias) and Section 3.2 (randomized instrument selection and the Rao–Blackwellized estimator and its variance), building on Ma, Wang and Wu (2023), <https://doi.org/10.1080/01621459.2025.2587321>, PMCID PMC13004071.
- X. Ma, J. Wang, C. Wu, "Breaking the winner's curse in Mendelian randomization: Rerandomized inverse variance weighted estimator", *Annals of Statistics* 51(1) (2023), 211–232, <https://doi.org/10.1214/22-AOS2247>: Lemma 1 (conditional unbiasedness of the estimator), Section 5.2 (the selection probability given the exposure estimate) and Lemma 3 (conditional unbiasedness of the variance estimate), numbering of arXiv:2302.10470.
