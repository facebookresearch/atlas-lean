# Bounded rates imply semi-balance

In the mean-field rate model, the coupling strength is taken to infinity while the connectivity and the external input stay fixed. This page asks which equation the limiting population rates satisfy when they converge and stay below the saturation rate of the f-I curve.

**Setting.** As in the mean-field rate model $\tau\dot r = -r + f(\overline{JK}[Wr + X])$ for $n$ populations, $r \in \mathbb R^n$ is the vector of population firing rates and $\tau > 0$ is a time constant. The effective connectivity $W$ ($n \times n$) has entries $w_{ab} = J_{ab}K_{ab}/\overline{JK}$. Here $K_{ab}$ is the mean number of connections from population $b$ to population $a$, $J_{ab}$ is their average strength, and $\overline{JK} = \operatorname{mean}(|J_{ab}|K_{ab})$ is the coupling strength. $X \in \mathbb R^n$ is the external input, $I \in \mathbb R^n$ is the vector of mean input currents to the populations, and $f$ is the f-I curve, applied entrywise. $M$ is the limit of $f$ at $+\infty$, the saturation rate. $r^\infty$ is the limit of $r$ as $\overline{JK} \to \infty$. Write $[\cdot]_+$ for the entrywise positive part, $[x]_+ = \max(0, x)$.

**Theorem.** *Theorem 2 (bounded rates imply semi-balance).* Let $W, X$ be fixed and suppose that for all large $\overline{JK}$, $I = \overline{JK}[Wr + X]$ and $r = f(I)$ with $f$ non-negative, non-decreasing, $\lim_{x \to -\infty} f(x) = 0$ and $\lim_{x\to\infty} f(x) = M \in (0, \infty]$. If $r^\infty = \lim_{\overline{JK}\to\infty} r$ exists with $r^\infty_a < M$ for all $a$, then

$$[\,W r^\infty + X + r^\infty\,]_+ = r^\infty .$$

Thus every large-coupling limit of networks whose rates converge below saturation ($r^\infty_a < M$ for all $a$) is semi-balanced.

## Depends on

- [Breakdown of the classical balanced state](breakdown-of-the-classical-balanced-state.md)
- [Semi-balanced states as rectified fixed points](semi-balanced-states-as-rectified-fixed-points.md)

## Proof depends on

None.

## Expansion

Let $c = \lim I_a/\overline{JK} = [Wr^\infty + X]_a$. If $c > 0$ then $I_a \to \infty$ and $r_a \to M$, which contradicts $r^\infty_a < M$. If $c < 0$ then $I_a \to -\infty$ and $r^\infty_a = 0$. The case $c = 0$ is balance.

## Sources

- C. Baker, V. Zhu, R. Rosenbaum, "Nonlinear stimulus representations in neural circuits with approximate excitatory-inhibitory balance", PLoS Computational Biology 16 (2020) e1008192, Methods, Theorem 4 (Eq. 8; Proof that the semi-balanced state is equivalent to bounding rates), <https://doi.org/10.1371/journal.pcbi.1008192> (PMC7526938).
