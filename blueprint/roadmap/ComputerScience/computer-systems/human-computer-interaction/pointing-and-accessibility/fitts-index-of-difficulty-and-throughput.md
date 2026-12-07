# Index of difficulty, effective width and throughput of aimed movements

Pointing studies summarize an aimed movement by an *index of difficulty* in bits. The quantities below are definitions; the relation between movement time and difficulty is an empirical law, not a definition stated here.

**Definitions.** Consider a movement of amplitude $D > 0$ along one axis to a target of width $W > 0$ measured along that axis. All logarithms are base 2 and indices are in bits.

1. *Shannon formulation* (Soukoreff and MacKenzie, Eq. (1)): $\mathrm{ID} = \log_2(D/W + 1)$.
2. *Effective width.* If the movement end points of one participant in one condition have standard deviation $\sigma > 0$ along the axis, Eq. (2) uses $W_e = 4.133\,\sigma$ (the rounded normal-entropy multiplier of Eq. (12)), and the *effective index* is $\mathrm{ID}_e = \log_2(D/W_e + 1)$, or $\log_2(D_e/W_e + 1)$ with $D_e$ the mean movement distance actually observed.
3. *Throughput.* For positive numbers of participants $y$ and conditions $x$, with mean movement times measured in seconds, $\mathrm{MT}_{ij} > 0$,

    $$
    \mathrm{TP} = \frac1y \sum_{i=1}^{y} \Big( \frac1x \sum_{j=1}^{x} \mathrm{ID}_{e,ij}/\mathrm{MT}_{ij} \Big)
    $$

    bits per second (the mean of per-participant means). Form each condition's ratio **before** averaging. For one participant with two conditions having effective indices $2$ and $4$ bits and mean times $0.5$ and $2$ seconds, the throughput is $(4+2)/2=3$ bits per second, not $(2+4)/(0.5+2)=2.4$. Durations supplied in milliseconds must be converted to seconds first. A zero endpoint standard deviation gives $W_e=0$, so that condition is outside the effective-index formula above; the definition does not assign it zero throughput.

For positive $D$ and $W$, the Shannon index is positive and depends only on $D/W$.

For normally distributed end points, a target of effective width centred at the mean contains about 96% of end points, leaving about 4% in the two tails (Eq. (13)).

**Example.** The tapping conditions in Table 1 of Soukoreff and MacKenzie cross $W \in \{0.25, 0.5, 1, 2\}$ in with $D \in \{2, 4, 8, 16\}$ in; the sixteen Shannon indices take only the seven values $1, 1.585, 2.322, 3.170, 4.087, 5.044, 6.022$ bits, for example $\log_2(2/0.25 + 1) = \log_2 9 \approx 3.170$.

**Boundary.** The channel-capacity analogy motivates the logarithm; the definition does not assert that movement time is linear in difficulty. Soukoreff and MacKenzie recommend using the same mean-of-means procedure to compare throughput across conditions and studies.

## Depends on

- [Differential entropy and Gaussian maximum entropy](../../../../InformationTheory/channel-coding/differential-entropy-and-gaussian-maximum-entropy.md)

## Proof depends on

- [Differential entropy and Gaussian maximum entropy](../../../../InformationTheory/channel-coding/differential-entropy-and-gaussian-maximum-entropy.md)

## Expansion

The following calculations are derived from the definitions. Holding $W$ fixed, increasing $D$ increases $D/W$; holding $D$ fixed, increasing $W$ decreases it. Since the logarithm is strictly increasing, the same comparisons hold for the index, and $\mathrm{ID}\ge1$ is equivalent to $1+D/W\ge2$, or $D\ge W$.

The normal-entropy multiplier also has a uniform-width interpretation. A uniform end point on an interval of width $w$ has differential entropy $\log_2 w$; a normal end point with standard deviation $\sigma$ has entropy $\tfrac12\log_2(2\pi e\sigma^2)$. Equating the entropies gives $w=\sqrt{2\pi e}\,\sigma$, whose multiplier rounds to 4.133.

## Sources

- R. W. Soukoreff and I. S. MacKenzie, "Towards a standard for pointing device evaluation, perspectives on 27 years of Fitts' law research in HCI", *International Journal of Human-Computer Studies* 61(6):751–789, 2004, [source text](https://doi.org/10.1016/j.ijhcs.2004.09.001): Eq. (1) Shannon formulation (p. 755); Eq. (2) $W_e = 4.133\sigma$ and Eq. (4) effective index (p. 756); Eq. (10) throughput as the mean of per-subject means (p. 760); Eqs. (12)–(13), entropy of a normal law $\log(\sqrt{2\pi e}\,\sigma)$ and the 4% tail reading (pp. 762–764); Table 1, the sixteen Fitts (1954) conditions and their seven distinct indices (p. 757).
