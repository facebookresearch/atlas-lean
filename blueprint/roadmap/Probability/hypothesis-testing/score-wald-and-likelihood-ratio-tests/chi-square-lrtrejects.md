# Chi-square likelihood-ratio test

With $df$ degrees of freedom and level $\alpha$, the
test rejects the null model with maximized log-likelihood $\ell_0$ in favour of the alternative
with maximized log-likelihood $\ell_1$ when $2(\ell_1 - \ell_0) > c_{df,\alpha}$, the upper
critical value of $\chi^2_{df}$ (`ProbabilityTheory.chiSquareCriticalValue df α`, which is $0$
for $\alpha \notin (0, 1)$).

## Sources

- S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of Adaptive Molecular Evolution Under Models of Codon Substitution", third paragraph (chi-square test of $2\Delta\ell$ with the difference in the number of free parameters as degrees of freedom).
