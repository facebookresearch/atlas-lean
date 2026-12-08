# Phase-locking value (PLV) and debiased pairwise phase consistency (PPC)

The phase-locking value measures consistency of the instantaneous phase difference between two bandlimited signals as the resultant length of unit phasors across trials, while pairwise phase consistency removes its finite-sample squared-bias term.

**Definition.** Let $\Delta\phi_1, \dots, \Delta\phi_N \in (-\pi, \pi]$ ($N \ge 1$) be instantaneous phase differences $\Delta\phi_n = \phi_{1,n}(t) - \phi_{2,n}(t)$ between two analytic or wavelet-filtered signals at time $t$ across $N$ trials (or across $N$ time samples). The **phase-locking value (PLV)** (sample mean resultant length) is

$$
\operatorname{PLV} = \left|\frac{1}{N}\sum_{n=1}^N e^{i\,\Delta\phi_n}\right| \in [0, 1].
$$

For $N \ge 2$, the **pairwise phase consistency (PPC)** (Vinck et al. 2010) is the average pairwise cosine of phase differences:

$$
\operatorname{PPC} = \frac{2}{N(N - 1)}\sum_{1 \le j < k \le N} \cos(\Delta\phi_j - \Delta\phi_k) = \frac{N\,\operatorname{PLV}^2 - 1}{N - 1} \in \left[-\frac{1}{N - 1},\, 1\right].
$$

Note that $\operatorname{PLV} = 1$ if and only if all $\Delta\phi_n$ agree modulo $2\pi$, and the algebraic identity $\operatorname{PPC} = (N\,\operatorname{PLV}^2 - 1)/(N - 1)$ holds identically because $|\sum_{n=1}^N e^{i\Delta\phi_n}|^2 = N + 2\sum_{j < k} \cos(\Delta\phi_j - \Delta\phi_k)$.

## Depends on

- [Hilbert transform and Gabor analytic signal](hilbert-transform-and-analytic-signal.md)

## Proof depends on

- [Hilbert transform and Gabor analytic signal](hilbert-transform-and-analytic-signal.md)

## Sources

- J.-P. Lachaux, E. Rodriguez, J. Martinerie and F. J. Varela, "Measuring phase synchrony in brain signals", *Human Brain Mapping* 8(4) (1999), 194–208, [doi:10.1002/(SICI)1097-0193(1999)8:4<194::AID-HBM4>3.0.CO;2-C](https://doi.org/10.1002/(SICI)1097-0193(1999)8:4<194::AID-HBM4>3.0.CO;2-C).
- M. Vinck, M. van Wingerden, T. Womelsdorf, P. Fries and C. M. A. Pennartz, "The pairwise phase consistency: A bias-free measure of rhythmic neuronal synchronization", *NeuroImage* 51(1) (2010), 112–122, Equations (14)–(15), [doi:10.1016/j.neuroimage.2010.01.073](https://doi.org/10.1016/j.neuroimage.2010.01.073).
