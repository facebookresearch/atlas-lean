# Distance from Hardy-Weinberg equilibrium on the X chromosome

At a diallelic X-chromosomal locus with alleles $A$ and $a$, let the genotypes $AA, Aa, aa$ have frequencies $\pi_1,\pi_2,\pi_3$ among females, all positive and with sum $1$, and let $A$ have frequency $p_Y$ among males, where $0<p_Y<1$. Write $p_1=\pi_1+\pi_2/2$ for the frequency of $A$ among females and $\operatorname{logit}(p)=\log p-\log(1-p)$. The signed disequilibrium components are

$$\Delta_f^{\pm}=\log\pi_2-\tfrac12(\log\pi_1+\log\pi_3)-\log 2,\qquad
\Delta_m^{\pm}=\operatorname{logit}(p_1)-\operatorname{logit}(p_Y),$$

the log relative excess heterozygosity in females and the log odds ratio of $A$ between the sexes. The *distance from Hardy-Weinberg equilibrium (HWE) on the X chromosome* is

$$\Delta=\sqrt{(\Delta_f^{\pm})^2+(\Delta_m^{\pm})^2}.$$

It [vanishes exactly](../diseq-dist-eq-zero-iff.md) at [HWE on the X chromosome](hardy-weinberg-equilibrium-on-the-x-chromosome.md).

The same formulas define $\Delta$ for arbitrary real numbers $\pi_1,\pi_2,\pi_3$ and $p_Y$, with $\log x$ read as $\log|x|$ for $x<0$ and $\log 0$ read as $0$.

## Sources

- Wellek S, Ziegler A, "Testing for goodness rather than lack of fit of an X-chromosomal SNP to the Hardy-Weinberg model", PLoS One 14(2):e0212344, Equations (7)-(19) and Propositions 1-3, <https://doi.org/10.1371/journal.pone.0212344>, PMCID PMC6383894.
