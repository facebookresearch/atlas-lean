# Joint asymptotic normality of the X-chromosomal disequilibrium components

**Setting.** At a diallelic X-chromosomal locus with alleles $A$ and $a$, females carry the genotypes $AA, Aa, aa$ with probabilities $\pi_1,\pi_2,\pi_3$, all positive and with sum $1$, and males carry the allele $A$ with probability $p_Y$, where $0<p_Y<1$. For $k=0,1,2,\dots$, a sample of $n_1(k)$ females and an independent sample of $n_2(k)$ males are drawn, where $N_k=n_1(k)+n_2(k)\to\infty$ and $n_1(k)/N_k\to\lambda$ with $0<\lambda<1$. The female genotype counts have the [multinomial distribution](../../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/multinomial-distribution/multinomial.md) $(X_1,X_2,X_3)\sim\mathrm{Mult}(n_1(k);\pi)$, and the number of alleles $A$ among the males is $Y\sim\mathrm{Bin}(n_2(k),p_Y)$.

Let $\Delta_f^{\pm}$ and $\Delta_m^{\pm}$ be the [signed disequilibrium components](distance-from-hardy-weinberg-equilibrium.md) at $(\pi,p_Y)$, and let $\hat\Delta_f^{\pm}$ and $\hat\Delta_m^{\pm}$ be the plug-in estimators, the same functions of the relative frequencies $\hat\pi_j=X_j/n_1(k)$ and $\hat p_Y=Y/n_2(k)$. In the estimators, $\log 0$ and quotients by $0$ are read as $0$.

**Proposition 1.** As $k\to\infty$, the pair

$$\sqrt{N_k}\,\big(\hat\Delta_f^{\pm}-\Delta_f^{\pm},\ \hat\Delta_m^{\pm}-\Delta_m^{\pm}\big)$$

[converges in distribution](../../../../Probability/convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/tendsto-in-distribution.md) to a pair of independent centered normal variables with variances

$$\sigma_f^2=\frac1\lambda\Big(\frac{1-\pi_2}{4\pi_1\pi_3}+\frac1{\pi_2}\Big),\qquad
\sigma_m^2=\frac{\pi_1+\pi_2/4-p_1^2}{\lambda\,p_1^2(1-p_1)^2}+\frac{1}{(1-\lambda)\,p_Y(1-p_Y)},$$

where $p_1=\pi_1+\pi_2/2$.

## Remarks

The source's claims beyond the statement above. The documentation of `sexVar` and `tendstoInDistribution_diseqHat` reports that the source's Eq. (14), for $\sigma_m^2$, uses the factor $(1+\pi_2/2)^2$ in the denominator where $p_1^2=(\pi_1+\pi_2/2)^2$ stands here.

## Sources

- Wellek S, Ziegler A, "Testing for goodness rather than lack of fit of an X-chromosomal SNP to the Hardy-Weinberg model", PLoS One 14(2):e0212344, Equations (7)-(19) and Propositions 1-3, <https://doi.org/10.1371/journal.pone.0212344>, PMCID PMC6383894.
