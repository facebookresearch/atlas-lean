# Slatkin and Hudson's star-genealogy theorem and mixed Poisson mismatch for exponentially growing populations

Under long exponential growth, all coalescence times of a sample are $t^\ast + O_p(1/\beta)$ with $t^\ast = \beta^{-1}\log(N_0\beta)$, so genealogies are nearly star-shaped and the pairwise mismatch is a concentrated mixed Poisson law.

Consider a haploid population whose size $t$ generations before the present is $N(t) = N_0e^{-\beta t}$ with $\beta \gt 0$, in the continuous-time approximation in which each pair of lineages coalesces at rate $1/N(t)$ at backward time $t$. Let $u$ be the mutation rate per sequence per generation under infinite sites, fix $n \ge 2$, and let $t^\ast = \beta^{-1}\log(N_0\beta)$.

**Theorem (Slatkin and Hudson, 1991).** Every coalescence time $T$ of the sample is obtained from the corresponding time $\tau$ of Kingman's $n$-coalescent by

$$
T = t^\ast + \frac1\beta\log\Bigl(\tau + \frac{1}{N_0\beta}\Bigr),
$$

and the number $K$ of differences between two sampled sequences is, given their coalescence time $T_2$, Poisson with mean $2uT_2$; in particular $T_2 = t^\ast + \beta^{-1}\log(E + 1/(N_0\beta))$ with $E \sim \mathrm{Exp}(1)$. Consequently, as $N_0\beta \to \infty$ with $\beta$ fixed, $T_2/t^\ast \to 1$ and $(T_{\mathrm{MRCA}} - T_2)/t^\ast \to 0$ in probability: the genealogy is asymptotically star-shaped, and the mismatch distribution, a Poisson mixture whose mean $2uT_2$ has fluctuations of order $u/\beta$, has, for fixed $u \gt 0$ as $N_0\beta \to \infty$, a mode that moves away from zero, unlike the geometric law of a constant-size population, whose mode is at zero; for $u = 0$ the count is identically zero.

## Depends on

- [The time-changed coalescent as the limit of a Wright–Fisher model of varying size](../site-frequency-spectrum-under-variable-populatio/derivation-of-the-time-changed-coalescent-from-a.md)
- [Kingman's coalescent](../../coalescents/merger-rate-dirac-zero.md)

## Proof depends on

- [Time to the most recent common ancestor](../../kingman-s-coalescent-and-watterson-s-estimator/tmrca.md)
- [Infinite-sites mutation on the Kingman genealogy](../poisson-mutation-on-the-kingman-genealogy/kingman-mutation-kernel.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The time-changed coalescent with cumulative pair hazard $\int_0^t e^{\beta r}dr/N_0 = (e^{\beta t}-1)/(N_0\beta)$ and its inverse.
2. The exact representation of all coalescence times through Kingman's coalescent, and the tightness of $\beta(T - t^\ast)$.
3. The conditional Poisson law of pairwise differences, the mixed Poisson mismatch distribution and its comparison with the constant-size case.

## Sources

- [Slatkin and Hudson, *Pairwise comparisons of mitochondrial DNA sequences in stable and exponentially growing populations*, Genetics (1991)](https://doi.org/10.1093/genetics/129.2.555)
