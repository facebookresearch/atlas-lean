# Asymptotic level of the X-chromosomal equivalence test

**Setting.** At a diallelic X-chromosomal locus with alleles $A$ and $a$, females carry the genotypes $AA, Aa, aa$ with probabilities $\pi_1,\pi_2,\pi_3$, all positive and with sum $1$, and males carry the allele $A$ with probability $p_Y$, where $0<p_Y<1$. For $k=0,1,2,\dots$, a sample of $n_1(k)$ females and an independent sample of $n_2(k)$ males are drawn, where $N_k=n_1(k)+n_2(k)\to\infty$ and $n_1(k)/N_k\to\lambda$ with $0<\lambda<1$. The female genotype counts have the [multinomial distribution](../../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/multinomial-distribution/multinomial.md) $(X_1,X_2,X_3)\sim\mathrm{Mult}(n_1(k);\pi)$, and the number of alleles $A$ among the males is $Y\sim\mathrm{Bin}(n_2(k),p_Y)$.

Let $\varepsilon>0$, let $z$ be a real number and let $\alpha=1-\Phi(z)$, where $\Phi$ is the standard normal distribution function. Suppose that the null hypothesis $\Delta\ge\varepsilon$ holds for the [distance from Hardy-Weinberg equilibrium](distance-from-hardy-weinberg-equilibrium.md) $\Delta$ at $(\pi,p_Y)$. Then for every $\delta>0$ there is a $k_0$ such that, for every $k\ge k_0$, the [equivalence test](rejection-region-of-the-equivalence-test.md) with margin $\varepsilon$ and critical value $z$, applied to the $k$-th pair of samples, rejects with probability at most $\alpha+\delta$.

So the test has asymptotic level $\alpha$ at each fixed $(\pi,p_Y)$ in the null hypothesis. The index $k_0$ may depend on $\pi$, $p_Y$ and the sample sizes: the bound is not claimed uniformly over the null hypothesis. At $\Delta=\varepsilon$ the rejection probability [tends to $\alpha$](../tendsto-rejects-of-eq-margin.md), and at $\Delta>\varepsilon$ it [tends to $0$](../tendsto-rejects-of-margin-lt.md).

## Sources

- Wellek S, Ziegler A, "Testing for goodness rather than lack of fit of an X-chromosomal SNP to the Hardy-Weinberg model", PLoS One 14(2):e0212344, Equations (7)-(19) and Propositions 1-3, <https://doi.org/10.1371/journal.pone.0212344>, PMCID PMC6383894.
