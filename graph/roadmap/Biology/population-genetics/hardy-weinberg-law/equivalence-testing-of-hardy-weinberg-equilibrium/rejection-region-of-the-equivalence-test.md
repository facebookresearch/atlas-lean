# Rejection region of the X-chromosomal equivalence test

For a margin $\varepsilon>0$, the goodness-of-fit problem of Hardy-Weinberg equilibrium (HWE) at a diallelic X-chromosomal locus is the equivalence problem

$$H_0:\ \Delta\ge\varepsilon\qquad\text{versus}\qquad H_1:\ \Delta<\varepsilon,$$

where $\Delta$ is the [distance from HWE on the X chromosome](distance-from-hardy-weinberg-equilibrium.md). Rejecting $H_0$ establishes approximate compatibility with HWE.

**Data.** Among $n_1$ sampled females, $x_1,x_2,x_3$ have the genotypes $AA, Aa, aa$; among $n_2$ sampled males, $y$ have the allele $A$. Put $N=n_1+n_2$, $\hat\pi_j=x_j/n_1$, $\hat p_Y=y/n_2$ and $\hat\lambda=n_1/N$.

**Variance.** For genotype frequencies $\pi=(\pi_1,\pi_2,\pi_3)$, an allele frequency $p_Y$ and a proportion $\lambda$ of females, let $p_1=\pi_1+\pi_2/2$, let $\Delta_f^{\pm}$ and $\Delta_m^{\pm}$ be the two components of $\Delta$, and put

$$\sigma_f^2=\frac1\lambda\Big(\frac{1-\pi_2}{4\pi_1\pi_3}+\frac1{\pi_2}\Big),\qquad
\sigma_m^2=\frac{\pi_1+\pi_2/4-p_1^2}{\lambda\,p_1^2(1-p_1)^2}+\frac{1}{(1-\lambda)\,p_Y(1-p_Y)},$$

$$\tau^2=\frac{(\Delta_f^{\pm})^2\sigma_f^2+(\Delta_m^{\pm})^2\sigma_m^2}{(\Delta_f^{\pm})^2+(\Delta_m^{\pm})^2}.$$

**Test.** Let $\hat\Delta$ and $\hat V$ be the values of $\Delta$ and $\tau^2$ at $\hat\pi$, $\hat p_Y$ and $\hat\lambda$, and put $\hat\tau=\sqrt{\hat V}$. The *equivalence test* with margin $\varepsilon$ and critical value $z$ rejects $H_0$ when

$$\hat\Delta+\frac{z\,\hat\tau}{\sqrt N}<\varepsilon.$$

For the nominal level $\alpha$, the critical value is $z=z_{1-\alpha}$, the point at which the standard normal distribution function equals $1-\alpha$.

In all these formulas $\log 0$ and quotients by $0$ are read as $0$, so that the test is defined for every pair of samples. As a definition, the rejection condition takes arbitrary real numbers $\varepsilon$ and $z$ and arbitrary natural numbers $n_1,n_2,x_1,x_2,x_3,y$; for numbers that are not the counts of two samples, $\log x$ is read as $\log|x|$ for $x<0$ and the square root of a negative number as $0$.

## Sources

- Wellek S, Ziegler A, "Testing for goodness rather than lack of fit of an X-chromosomal SNP to the Hardy-Weinberg model", PLoS One 14(2):e0212344, Equations (7)-(19) and Propositions 1-3, <https://doi.org/10.1371/journal.pone.0212344>, PMCID PMC6383894.
