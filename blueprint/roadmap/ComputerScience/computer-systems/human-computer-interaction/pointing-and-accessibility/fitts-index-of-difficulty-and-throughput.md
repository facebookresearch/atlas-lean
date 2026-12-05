# Index of difficulty, effective width and throughput of aimed movements

Pointing studies summarize an aimed movement by an *index of difficulty* in bits. The quantities below are definitions; whether movement time follows them is an empirical question, treated separately as Fitts's law.

**Definitions.** Consider a movement of amplitude $D > 0$ along one axis to a target of width $W > 0$ measured along that axis. All logarithms are base 2 and indices are in bits.

1. *Shannon formulation* (Soukoreff and MacKenzie, Eq. (1)): $\mathrm{ID} = \log_2(D/W + 1)$.
2. *Effective width.* If the movement end points of one participant in one condition have standard deviation $\sigma > 0$ along the axis, $W_e = \sqrt{2\pi e}\,\sigma \approx 4.133\,\sigma$, and the *effective index* is $\mathrm{ID}_e = \log_2(D/W_e + 1)$, or $\log_2(D_e/W_e + 1)$ with $D_e$ the mean movement distance actually observed.
3. *Throughput.* For positive numbers of participants $y$ and conditions $x$, with mean movement times measured in seconds, $\mathrm{MT}_{ij} > 0$,

    $$
    \mathrm{TP} = \frac1y \sum_{i=1}^{y} \Big( \frac1x \sum_{j=1}^{x} \mathrm{ID}_{e,ij}/\mathrm{MT}_{ij} \Big)
    $$

    bits per second (the mean of per-participant means). Form each condition's ratio **before** averaging. For one participant with two conditions having effective indices $2$ and $4$ bits and mean times $0.5$ and $2$ seconds, the throughput is $(4+2)/2=3$ bits per second, not $(2+4)/(0.5+2)=2.4$. Durations supplied in milliseconds must be converted to seconds first. A zero endpoint standard deviation gives $W_e=0$, so that condition is outside the effective-index formula above; the definition does not assign it zero throughput.

**Mathematical consequences.** $\mathrm{ID}$ depends only on the ratio $D/W$; it is positive, strictly increasing in $D$ and strictly decreasing in $W$, and $\mathrm{ID} \ge 1$ exactly when $D \ge W$.

The effective width $W_e = \sqrt{2\pi e}\,\sigma$ is the width of the uniform law whose differential entropy equals that of a normal law with standard deviation $\sigma$: $\log_2 w = \tfrac12\log_2(2\pi e\sigma^2)$ gives $w = \sqrt{2\pi e}\,\sigma$. The interval of that width centred at the mean holds the normal law with probability $2\Phi(\sqrt{2\pi e}/2) - 1 \approx 0.961$, which is why $W_e$ is read as a target that about 96% of normally distributed end points hit.

**Example.** The tapping conditions in Table 1 of Soukoreff and MacKenzie cross $W \in \{0.25, 0.5, 1, 2\}$ in with $D \in \{2, 4, 8, 16\}$ in; the sixteen Shannon indices take only the seven values $1, 1.585, 2.322, 3.170, 4.087, 5.044, 6.022$ bits, for example $\log_2(2/0.25 + 1) = \log_2 9 \approx 3.170$.

**Boundary.** These are measurement conventions. The analogy with Shannon's channel capacity motivates the logarithm but is not a derivation: nothing here makes movement time linear in $\mathrm{ID}$. Throughput values are comparable across studies only when computed by the same procedure (effective width per participant and condition, mean of means), which is what the recommendations of Soukoreff and MacKenzie recommend.

## Depends on

- [Differential entropy and Gaussian maximum entropy](../../../../InformationTheory/channel-coding/differential-entropy-and-gaussian-maximum-entropy.md)

## Proof depends on

- [Differential entropy and Gaussian maximum entropy](../../../../InformationTheory/channel-coding/differential-entropy-and-gaussian-maximum-entropy.md)

## Sources

- R. W. Soukoreff and I. S. MacKenzie, "Towards a standard for pointing device evaluation, perspectives on 27 years of Fitts' law research in HCI", *International Journal of Human-Computer Studies* 61(6):751–789, 2004, [source text](https://doi.org/10.1016/j.ijhcs.2004.09.001): Eq. (1) Shannon formulation (p. 755); Eq. (2) $W_e = 4.133\sigma$ and Eq. (4) effective index (p. 756); Eq. (10) throughput as the mean of per-subject means (p. 760); Eqs. (12)–(13), entropy of a normal law $\log(\sqrt{2\pi e}\,\sigma)$ and the 4% tail reading (pp. 762–764); Table 1, the sixteen Fitts (1954) conditions and their seven distinct indices (p. 757).
