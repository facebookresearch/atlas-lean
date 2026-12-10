# Division rate is the hazard of the IMT density

This page is about recovering the age-dependent division rate of a cell population from its intermitotic-time (IMT) distribution, the distribution of cell ages at division. It asks how the division rate can be read off from that distribution when no cell dies.

**Setting.** Cells of age $a$ (time since birth) divide at age-dependent rate $\beta(a)\ge0$ and die at rate $\mu\ge0$. In exponents, $\int_0^a\beta$ stands for $\int_0^a\beta(a')\,da'$, and $\int_0^\infty\beta$ stands for $\lim_{a\to\infty}\int_0^a\beta(a')\,da'$. The probability that a cell has not divided by age $a$ is $e^{-\int_0^a\beta}$, so one assumes $\int_0^\infty\beta=\infty$ (every cell eventually divides). The limiting IMT distribution of a tracked cohort is

$$
I_\infty(a)=\frac{\beta(a)e^{-\int_0^a(\beta+\mu)}}{\int_0^\infty\beta(s)e^{-\int_0^s(\beta+\mu)}\,ds}.
$$

The hazard function of a probability density $g$ on $[0,\infty)$ is $a\mapsto g(a)\big/\int_a^\infty g(s)\,ds$, the rate of the event at age $a$ among those for which it has not yet happened.

**Theorem.** Assume $\int_0^\infty\beta=\infty$. Without death ($\mu=0$), $I_\infty(a)=\beta(a)e^{-\int_0^a\beta}$ is the density of the division age, and the division rate is its hazard function:
$$
\beta(a)=\frac{I_\infty(a)}{\int_a^\infty I_\infty(s)\,ds}.
$$

## Expansion

The inversion follows from $\frac{d}{da}e^{-\int_0^a\beta}=-I_\infty(a)$, so $\int_a^\infty I_\infty=e^{-\int_0^a\beta}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. Gabriel, S. P. Garbett, V. Quaranta, D. R. Tyson and G. F. Webb, "The contribution of age structure to cell population responses to targeted therapeutics", arXiv:1112.1590 (2011), Section 4.1 (the case $\mu=0$, Eq. (inverse)), <https://doi.org/10.48550/arXiv.1112.1590>.
