# Range bounds of the Tort modulation index

Tort's modulation index ranges over $[0, 1]$ with exact boundary characterizations.

**Theorem (Tort et al. 2010).** Fix $B \ge 2$ equal phase bins. For any valid amplitude-phase profile $P$ ($P_b \ge 0$, $\sum_{b=1}^B P_b = 1$), the Tort modulation index $\operatorname{MI} = D_{\mathrm{KL}}(P \| U_B) / \log B$ satisfies $0 \le \operatorname{MI} \le 1$, with $\operatorname{MI} = 0$ if and only if $\bar{A}_1 = \dots = \bar{A}_B$ (uniform mean amplitude across phase bins), and $\operatorname{MI} = 1$ if and only if $P_b = 1$ for a single bin $b$ and $0$ for all others.

**Proof sketch.** By definition, $D_{\mathrm{KL}}(P \| U_B) = \log B - H(P)$ where $H(P) = -\sum_{b=1}^B P_b \log P_b$ satisfies $0 \le H(P) \le \log B$, with $H(P) = \log B$ if and only if $P = U_B$ and $H(P) = 0$ if and only if $P$ is a point mass on a single bin.

## Depends on

- [Phase-amplitude coupling: mean vector length and Tort modulation index](phase-amplitude-coupling-modulation-index.md)

## Proof depends on

- [Phase-amplitude coupling: mean vector length and Tort modulation index](phase-amplitude-coupling-modulation-index.md)

## Sources

- A. B. L. Tort, R. Komorowski, H. Eichenbaum and N. Kopell, "Measuring phase-amplitude coupling between neuronal oscillations of different frequencies", *Journal of Neurophysiology* 104(2) (2010), 1195–1210, Equations (1)–(3), [doi:10.1152/jn.00106.2010](https://doi.org/10.1152/jn.00106.2010).
