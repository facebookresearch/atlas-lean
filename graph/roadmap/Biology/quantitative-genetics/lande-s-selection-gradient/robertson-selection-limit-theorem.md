# Half-life and optimal selected fraction of Robertson's selection limit

This node covers two results of A. Robertson's theory of limits in artificial selection (1960) beyond the total advance stated in [Robertson's limit of artificial selection](../../population-genetics/diffusion-theory/wright-fisher-diffusion/robertson-s-limit-of-artificial-selection.md), which under weak selection is $2N_e$ times the first-generation response. Consider an additive trait controlled by many unlinked biallelic loci of small effect, in a population of effective size $N_e$ without new mutations, under truncation selection that keeps the fraction $q \in (0, 1)$ of the population with the highest phenotypes. For a normally distributed phenotype truncated at the standardized point $x$ with $1 - \Phi(x) = q$, the selection intensity is $i(q) = \varphi(x)/q$, the locus with effect $a_k$ has selective advantage $s_k = i\, a_k/\sigma_P$, and the first-generation response is $R_1 = i h^2 \sigma_P$. Assume $2 N_e s_k \ll 1$ at every locus, so that the total advance is $R_\infty \approx 2 N_e R_1$.

1. (Half-life) With genes of small effect, the additive variance, and with it the response per generation, decays like heterozygosity under drift, by the factor $1 - 1/(2N_e)$ per generation. The cumulative response after $t$ generations is

    $$
    R_1 \sum_{\tau = 0}^{t - 1} \Bigl(1 - \frac{1}{2N_e}\Bigr)^{\tau} = 2 N_e R_1 \Bigl(1 - \Bigl(1 - \frac{1}{2N_e}\Bigr)^{t}\Bigr),
    $$

    so half of the limit is reached after $t_{1/2} = \ln 2 / \bigl(-\ln(1 - 1/(2N_e))\bigr) \approx 2 N_e \ln 2 \approx 1.4\, N_e$ generations.

2. (Optimal selected fraction) If the effective size is proportional to the number of selected parents, $N_e = M q$ with $M > 0$ fixed, then

    $$
    2 N_e R_1 = 2 M h^2 \sigma_P\, q\, i(q) = 2 M h^2 \sigma_P\, \varphi(x),
    $$

    which is largest at $x = 0$, that is, when half of the population is selected, $q = 1/2$. With $N_e$ held fixed instead, $2 N_e R_1$ increases with the intensity $i$, so the optimum $q = 1/2$ depends on the proportionality $N_e = M q$, as well as on the small-effect assumption $2 N_e s_k \ll 1$ behind $R_\infty \approx 2 N_e R_1$.

## Depends on

- [Robertson's limit of artificial selection](../../population-genetics/diffusion-theory/wright-fisher-diffusion/robertson-s-limit-of-artificial-selection.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Additive multilocus trait model under truncation selection of the fraction $q$ with intensity $i(q) = \varphi(x)/q$, relating the single-locus selection coefficient $s_k = i a_k / \sigma_P$ to the first-generation response $R_1 = i h^2 \sigma_P$.
2. Decay of the additive variance by the factor $1 - 1/(2N_e)$ per generation for genes of small effect, the cumulative response $2 N_e R_1 (1 - (1 - 1/(2N_e))^t)$, and the half-life $t_{1/2} \approx 2 N_e \ln 2$.
3. Maximization of $q\, i(q) = \varphi(x)$ at $q = 1/2$, giving the optimal selected fraction when $N_e$ is proportional to $q$.

## Sources

- A. Robertson, "A theory of limits in artificial selection", *Proceedings of the Royal Society of London B* 153 (1960), 234–249.
- D. S. Falconer and T. F. C. Mackay, *Introduction to Quantitative Genetics*, 4th ed., Longman, Harlow, 1996, Chapter 12.
