# Asymptotic power of the X-chromosomal equivalence test

**Setting.** At a diallelic X-chromosomal locus with alleles $A$ and $a$, females carry the genotypes $AA, Aa, aa$ with probabilities $\pi_1,\pi_2,\pi_3$, all positive and with sum $1$, and males carry the allele $A$ with probability $p_Y$, where $0<p_Y<1$. For $k=0,1,2,\dots$, a sample of $n_1(k)$ females and an independent sample of $n_2(k)$ males are drawn, where $N_k=n_1(k)+n_2(k)\to\infty$ and $n_1(k)/N_k\to\lambda$ with $0<\lambda<1$. The female genotype counts have the [multinomial distribution](../../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/multinomial-distribution/multinomial.md) $(X_1,X_2,X_3)\sim\mathrm{Mult}(n_1(k);\pi)$, and the number of alleles $A$ among the males is $Y\sim\mathrm{Bin}(n_2(k),p_Y)$.

Suppose that the [distance from Hardy-Weinberg equilibrium](distance-from-hardy-weinberg-equilibrium.md) $\Delta$ at $(\pi,p_Y)$ is positive, and let $\tau=\sqrt{\tau^2}$, where $\tau^2$ is the [limit variance of its plug-in estimator](asymptotic-normality-of-the-distance.md). Let $\varepsilon$ and $z$ be real numbers, and let $P_k$ be the probability that the [equivalence test](rejection-region-of-the-equivalence-test.md) with margin $\varepsilon$ and critical value $z$, applied to the $k$-th pair of samples, rejects. Then

$$P_k-\Phi\Big(\frac{\sqrt{N_k}\,(\varepsilon-\Delta)}{\tau}-z\Big)\longrightarrow 0\qquad(k\to\infty),$$

where $\Phi$ is the standard normal distribution function. The critical value at nominal level $\alpha$ is $z=z_{1-\alpha}$, with $\Phi(z_{1-\alpha})=1-\alpha$. At $0<\Delta<\varepsilon$ the rejection probability [tends to $1$](../tendsto-rejects-of-lt-margin.md).

## Remarks

The source's claims beyond the statement above. For sample-size planning at a fixed alternative with $0<\Delta<\varepsilon$, Wellek and Ziegler use the normal approximation $\Phi\big((\sqrt N(\varepsilon-\Delta)-z_{1-\alpha}\tilde\tau)/\tau\big)$, where $\Phi$ is the standard normal distribution function. Here $\tau$ is evaluated at the alternative and $\tilde\tau$ at a parameter on the boundary $\Delta=\varepsilon$. They solve for $N$ at a target power (Materials and methods, "Planning a study under a non-null alternative", Eqs. (21) and (22)).

## Sources

- Wellek S, Ziegler A, "Testing for goodness rather than lack of fit of an X-chromosomal SNP to the Hardy-Weinberg model", PLoS One 14(2):e0212344, Equations (7)-(19) and Propositions 1-3, <https://doi.org/10.1371/journal.pone.0212344>, PMCID PMC6383894.
