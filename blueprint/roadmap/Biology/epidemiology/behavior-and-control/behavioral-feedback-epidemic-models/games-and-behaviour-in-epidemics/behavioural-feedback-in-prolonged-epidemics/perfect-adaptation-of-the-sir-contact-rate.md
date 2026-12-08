# Perfect adaptation of the SIR contact rate

This page concerns the long-term level of the contact rate in the reduced system of an SIR epidemic whose contact rate adapts to prevalence. It asks how that level depends on the perception parameter $u$.

**Setting.** In an SIR epidemic in a large population, with $S$ susceptibles, $I$ infectives, intrinsic infection rate $c > 0$ and removal rate $\gamma > 0$, let the contact rate $\beta(t)$ respond to prevalence: society relaxes towards a desired rate that falls as infections rise,

$$\dot S = -c\,\beta S I, \qquad \dot I = c\,\beta S I - \gamma I, \qquad \dot\beta = -\alpha\big(g(\beta) - h(uI)\big),$$

where $\alpha > 0$ is the adaptation speed, $u > 0$ is a control "knob" scaling the perceived severity of the disease, and (A1) $g, h$ are $C^1$, (A2) $h$ is positive and strictly decreasing, (A3) $g$ is nonnegative and strictly increasing (on $[0,\infty)$). When susceptibles are many times more numerous than infectives, write $S = \tilde S/\varepsilon$ with a small parameter $0 < \varepsilon \ll 1$. Then $\tilde S$ is slow and, on the fast time scale with $c_s = c\,S$ frozen, the dynamics reduce to

$$\dot I = c_s\,\beta I - \gamma I, \qquad \dot\beta = -\alpha\big(g(\beta) - h(uI)\big).$$

Assume (A4) $g(\gamma/c_s)$ lies in the interior of the range of $h$. Then the reduced system has a positive (endemic) steady state, and $\beta_e$ denotes its contact rate. The parameter $u$ is held constant, or changed by a step to a new constant value.

**Proposition.** Assume (A1)–(A4). The contact rate always returns to $\beta_e = \gamma/c_s$ regardless of $u$.

## Expansion

At the endemic state the infection grows exactly when $c_s\beta > \gamma$, so the infective equation acts as an integral controller on the contact rate: integrating $\dot{\log I} = c_s\beta - \gamma$ forces $\beta \to \gamma/c_s$, the value at which the effective reproduction number equals one, independent of the perception parameter; this is perfect adaptation.

## Sources

- M. Ali Al-Radhawi, Mahdiar Sadeghi, Eduardo D. Sontag, "Long-Term Regulation of Prolonged Epidemic Outbreaks in Large Populations via Adaptive Control: A Singular Perturbation Approach", IEEE Control Systems Letters 6 (2022), 578–583, <https://doi.org/10.1109/lcsys.2021.3083983>. Published version of arXiv:2103.08488, cited next; locators there refer to the arXiv version.
- M. Ali Al-Radhawi, Mahdiar Sadeghi, Eduardo D. Sontag, "Long-term regulation of prolonged epidemic outbreaks in large populations via adaptive control: a singular perturbation approach", arXiv:2103.08488 (2021), Section 4.1.3 (Adaptation to step inputs), <https://doi.org/10.48550/arXiv.2103.08488>.
