# Disease-free state instability in adaptive SIR

This page concerns the reduced (fast) system of an SIR epidemic whose contact rate adapts to prevalence. It asks what the existence of an endemic steady state implies for the stability of the disease-free steady state.

**Setting.** In an SIR epidemic in a large population, with $S$ susceptibles, $I$ infectives, intrinsic infection rate $c > 0$ and removal rate $\gamma > 0$, let the contact rate $\beta(t)$ respond to prevalence: society relaxes towards a desired rate that falls as infections rise,

$$\dot S = -c\,\beta S I, \qquad \dot I = c\,\beta S I - \gamma I, \qquad \dot\beta = -\alpha\big(g(\beta) - h(uI)\big),$$

where $\alpha > 0$ is the adaptation speed, $u > 0$ is a control "knob" scaling the perceived severity of the disease, and (A1) $g, h$ are $C^1$, (A2) $h$ is positive and strictly decreasing, (A3) $g$ is nonnegative and strictly increasing (on $[0,\infty)$). When susceptibles are many times more numerous than infectives, write $S = \tilde S/\varepsilon$ with a small parameter $0 < \varepsilon \ll 1$. Then $\tilde S$ is slow and, on the fast time scale with $c_s = c\,S$ frozen, the dynamics reduce to

$$\dot I = c_s\,\beta I - \gamma I, \qquad \dot\beta = -\alpha\big(g(\beta) - h(uI)\big).$$

A steady state of this reduced system is *disease-free* when $I = 0$. Then $\beta = \beta_d$ with $g(\beta_d) = h(0)$, and such a state exists when $h(0)$ lies in the range of $g$. A steady state is *endemic* when $I > 0$. A steady state is exponentially unstable when the Jacobian of the reduced system there has an eigenvalue with positive real part.

**Proposition.** Assume (A1)–(A3). If the endemic steady state exists, the disease-free steady state of the reduced system is exponentially unstable.

## Sources

- M. Ali Al-Radhawi, Mahdiar Sadeghi, Eduardo D. Sontag, "Long-Term Regulation of Prolonged Epidemic Outbreaks in Large Populations via Adaptive Control: A Singular Perturbation Approach", IEEE Control Systems Letters 6 (2022), 578–583, <https://doi.org/10.1109/lcsys.2021.3083983>. Published version of arXiv:2103.08488, cited next; locators there refer to the arXiv version.
- M. Ali Al-Radhawi, Mahdiar Sadeghi, Eduardo D. Sontag, "Long-term regulation of prolonged epidemic outbreaks in large populations via adaptive control: a singular perturbation approach", arXiv:2103.08488 (2021), Section 3.1, Proposition 1, <https://doi.org/10.48550/arXiv.2103.08488>.
