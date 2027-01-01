# Asymptotic normality of the X-chromosomal distance

**Setting.** At a diallelic X-chromosomal locus with alleles $A$ and $a$, females carry the genotypes $AA, Aa, aa$ with probabilities $\pi_1,\pi_2,\pi_3$, all positive and with sum $1$, and males carry the allele $A$ with probability $p_Y$, where $0<p_Y<1$. For $k=0,1,2,\dots$, a sample of $n_1(k)$ females and an independent sample of $n_2(k)$ males are drawn, where $N_k=n_1(k)+n_2(k)\to\infty$ and $n_1(k)/N_k\to\lambda$ with $0<\lambda<1$. The female genotype counts have the [multinomial distribution](../../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/multinomial-distribution/multinomial.md) $(X_1,X_2,X_3)\sim\mathrm{Mult}(n_1(k);\pi)$, and the number of alleles $A$ among the males is $Y\sim\mathrm{Bin}(n_2(k),p_Y)$.

Let $\Delta$ be the [distance from Hardy-Weinberg equilibrium](distance-from-hardy-weinberg-equilibrium.md) at $(\pi,p_Y)$, with components $\Delta_f^{\pm}$ and $\Delta_m^{\pm}$, and let $\hat\Delta$ be the plug-in estimator, the same function of the relative frequencies $\hat\pi_j=X_j/n_1(k)$ and $\hat p_Y=Y/n_2(k)$. In the estimator, $\log 0$ and quotients by $0$ are read as $0$.

**Proposition 2.** If $\Delta>0$, then as $k\to\infty$ the variable $\sqrt{N_k}\,(\hat\Delta-\Delta)$ [converges in distribution](../../../../Probability/convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/tendsto-in-distribution.md) to a centered normal variable with variance

$$\tau^2=\frac{(\Delta_f^{\pm})^2\sigma_f^2+(\Delta_m^{\pm})^2\sigma_m^2}{(\Delta_f^{\pm})^2+(\Delta_m^{\pm})^2},$$

where $\sigma_f^2$ and $\sigma_m^2$ are the limit variances of [the two components](joint-asymptotic-normality-of-the-components.md).

## Remarks

The source's claims beyond the statement above. At $\Delta=0$ the limit of $\sqrt N\hat\Delta$ is instead the norm of a centered Gaussian vector whose two component variances need not be equal, with an explicit distribution function used for small-$\Delta$ calibration.

## Sources

- Wellek S, Ziegler A, "Testing for goodness rather than lack of fit of an X-chromosomal SNP to the Hardy-Weinberg model", PLoS One 14(2):e0212344, Equations (7)-(19) and Propositions 1-3, <https://doi.org/10.1371/journal.pone.0212344>, PMCID PMC6383894.
