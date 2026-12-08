# Finite-sample bias of PLV, unbiasedness of PPC, and Rayleigh null law

For independent identically distributed trial phases, squared PLV carries a nonnegative sample-size bias $(1 - \rho^2)/N$ (strictly positive whenever $\rho < 1$) that PPC eliminates completely, while under the uniform circular null $N\,\operatorname{PLV}^2$ converges to an exponential (Rayleigh) law.

**Theorem.** Let $\Delta\phi_1, \dots, \Delta\phi_N$ ($N \ge 2$) be i.i.d. random angles on $(-\pi, \pi]$ with population mean resultant length $\rho = \bigl|\mathbb{E}[e^{i\Delta\phi_1}]\bigr| \in [0, 1]$. Then:

1. **Exact squared-PLV bias and PPC unbiasedness:**

$$
\mathbb{E}\bigl[\operatorname{PLV}^2\bigr] = \rho^2 + \frac{1 - \rho^2}{N}, \qquad \mathbb{E}[\operatorname{PPC}] = \rho^2.
$$

In particular, under the uniform null $\Delta\phi_n \stackrel{\text{i.i.d.}}{\sim} \operatorname{Uniform}(-\pi, \pi)$ ($\rho = 0$), $\mathbb{E}[\operatorname{PLV}^2] = 1/N > 0$ whereas $\mathbb{E}[\operatorname{PPC}] = 0$.

2. **Asymptotic Rayleigh null distribution:** Under the uniform null $\Delta\phi_n \stackrel{\text{i.i.d.}}{\sim} \operatorname{Uniform}(-\pi, \pi)$, the Rayleigh statistic $Z_N = N\,\operatorname{PLV}^2$ satisfies

$$
2 Z_N = 2 N\,\operatorname{PLV}^2 \xrightarrow{d} \chi^2_2 \qquad (N \to \infty),
$$

so $\lim_{N \to \infty} \mathbb{P}(N\,\operatorname{PLV}^2 \ge z) = e^{-z}$ for every $z \ge 0$.

**Proof sketch.** Writing $u_n = e^{i\Delta\phi_n}$, independence gives $\mathbb{E}[u_j \overline{u_k}] = \mathbb{E}[u_j]\overline{\mathbb{E}[u_k]} = \rho^2$ for $j \ne k$ and $|u_n|^2 = 1$, so $\mathbb{E}[|\sum_n u_n|^2] = N + N(N - 1)\rho^2$, proving part 1 immediately and giving $\mathbb{E}[\operatorname{PPC}] = \frac{N(\rho^2 + (1-\rho^2)/N) - 1}{N - 1} = \rho^2$. Under the uniform null, the vectors $v_n = (\cos\Delta\phi_n, \sin\Delta\phi_n)^{\mathsf{T}}$ are i.i.d. with mean $0$ and covariance $\frac{1}{2} I_2$; by the bivariate central limit theorem, $\sqrt{2/N}\sum_{n=1}^N v_n \xrightarrow{d} \mathcal{N}(0, I_2)$, whose squared Euclidean norm $2 N\,\operatorname{PLV}^2$ converges to $\chi^2_2$.

## Depends on

- [Phase-locking value (PLV) and debiased pairwise phase consistency (PPC)](phase-locking-value.md)
- [Chi-square distribution](../../../Probability/distributions/continuous/chi-square-distribution/chi-square-measure.md)

## Proof depends on

- [Phase-locking value (PLV) and debiased pairwise phase consistency (PPC)](phase-locking-value.md)
- [Chi-square distribution](../../../Probability/distributions/continuous/chi-square-distribution/chi-square-measure.md)
- [Multivariate central limit theorem](../../../Probability/central-limit-theorems/multivariate-central-limit-theorem/tendsto-in-distribution-inv-sqrt-smul-su.md)

## Sources

- K. V. Mardia and P. E. Jupp, *Directional Statistics*, Wiley, 2000, Sections 4.8 and 6.3.1, [doi:10.1002/9780470316979](https://doi.org/10.1002/9780470316979).
- M. Vinck, M. van Wingerden, T. Womelsdorf, P. Fries and C. M. A. Pennartz, "The pairwise phase consistency: A bias-free measure of rhythmic neuronal synchronization", *NeuroImage* 51(1) (2010), 112–122, Appendix A, [doi:10.1016/j.neuroimage.2010.01.073](https://doi.org/10.1016/j.neuroimage.2010.01.073).
