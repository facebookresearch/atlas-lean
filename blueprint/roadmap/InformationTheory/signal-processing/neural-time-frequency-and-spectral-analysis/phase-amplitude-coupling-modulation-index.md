# Phase-amplitude coupling: mean vector length and Tort modulation index

Cross-frequency phase-amplitude coupling (PAC) quantifies how the amplitude envelope of a high-frequency oscillation varies with the instantaneous phase of a low-frequency rhythm, via either Canolty's mean vector length or Tort's Kullback–Leibler modulation index.

**Definition.** Let $\phi_L(1), \dots, \phi_L(T) \in (-\pi, \pi]$ be the instantaneous phase of a low-frequency bandlimited signal and let $A_H(1), \dots, A_H(T) \ge 0$ be the instantaneous amplitude envelope of a high-frequency bandlimited signal across $T \ge 1$ samples.

1. **Canolty mean vector length (MVL):**

$$
\operatorname{MVL} = \left|\frac{1}{T}\sum_{t=1}^T A_H(t)\,e^{i\,\phi_L(t)}\right|,
$$

with scale-normalized form $\operatorname{MVL}_{\mathrm{norm}} = \operatorname{MVL} / \sqrt{\frac{1}{T}\sum_{t=1}^T A_H(t)^2}$ whenever $\sum_{t=1}^T A_H(t)^2 > 0$.

2. **Tort Kullback–Leibler modulation index (MI):** Partition $(-\pi, \pi]$ into $B \ge 2$ equal-width phase bins $I_1, \dots, I_B$ of width $2\pi / B$, with bin counts $n_b = \#\{t : \phi_L(t) \in I_b\} \ge 1$ and mean high-frequency amplitudes $\bar{A}_b = \frac{1}{n_b}\sum_{t : \phi_L(t) \in I_b} A_H(t)$. Assuming $\sum_{j=1}^B \bar{A}_j > 0$, define the normalized amplitude-phase distribution $P_b = \bar{A}_b / \sum_{j=1}^B \bar{A}_j$ ($b = 1, \dots, B$) and the uniform distribution $U_B = (1/B, \dots, 1/B)$. The **modulation index** is

$$
\operatorname{MI} = \frac{D_{\mathrm{KL}}(P \| U_B)}{\log B} = \frac{1}{\log B}\sum_{b=1}^B P_b \log(B P_b),
$$

with the convention $0 \log 0 = 0$.

## Depends on

- [Hilbert transform and Gabor analytic signal](hilbert-transform-and-analytic-signal.md)

## Proof depends on

- [Hilbert transform and Gabor analytic signal](hilbert-transform-and-analytic-signal.md)

## Sources

- R. T. Canolty, E. Edwards, S. S. Dalal, M. Soltani, S. S. Nagarajan, H. E. Kirsch, M. S. Berger, N. M. Barbaro and R. T. Knight, "High gamma power is phase-locked to theta oscillations in human neocortex", *Science* 313(5793) (2006), 1626–1628, [doi:10.1126/science.1128115](https://doi.org/10.1126/science.1128115).
- A. B. L. Tort, R. Komorowski, H. Eichenbaum and N. Kopell, "Measuring phase-amplitude coupling between neuronal oscillations of different frequencies", *Journal of Neurophysiology* 104(2) (2010), 1195–1210, Equations (1)–(3), [doi:10.1152/jn.00106.2010](https://doi.org/10.1152/jn.00106.2010).
