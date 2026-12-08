# Set-point control of the infective level

This page concerns how to choose the perception parameter $u$ of the adaptive SIR model so that the infectives settle at a prescribed quasi-steady level.

**Setting.** In an SIR epidemic in a large population, with $S$ susceptibles, $I$ infectives, intrinsic infection rate $c > 0$ and removal rate $\gamma > 0$, let the contact rate $\beta(t)$ respond to prevalence: society relaxes towards a desired rate that falls as infections rise,

$$\dot S = -c\,\beta S I, \qquad \dot I = c\,\beta S I - \gamma I, \qquad \dot\beta = -\alpha\big(g(\beta) - h(uI)\big),$$

where $\alpha > 0$ is the adaptation speed, $u > 0$ is a control "knob" scaling the perceived severity of the disease, and (A1) $g, h$ are $C^1$, (A2) $h$ is positive and strictly decreasing, (A3) $g$ is nonnegative and strictly increasing (on $[0,\infty)$). When susceptibles are many times more numerous than infectives, write $S = \tilde S/\varepsilon$ with a small parameter $0 < \varepsilon \ll 1$. Then $\tilde S$ is slow and, on the fast time scale with $c_s = c\,S$ frozen, the dynamics reduce to

$$\dot I = c_s\,\beta I - \gamma I, \qquad \dot\beta = -\alpha\big(g(\beta) - h(uI)\big).$$

Assume (A4) $g(\gamma/c_s)$ lies in the interior of the range of $h$. The quasi-steady level of the infectives is the infective coordinate $I_e$ of the positive steady state of the reduced system, which the full model tracks while $\tilde S$ changes slowly. Write $h^{-1}$ for the inverse function of $h$.

**Proposition.** Assume (A1)–(A4). To hold infectives at a target quasi-steady level $I^\ast > 0$, choose $u = h^{-1}\big(g(\gamma/c_s)\big)/I^\ast$.

## Expansion

The model explains long plateaus of prevalence in prolonged outbreaks: susceptible depletion is slow, and behavioural feedback holds the epidemic near criticality, with the plateau height set by public perception.

## Sources

- M. Ali Al-Radhawi, Mahdiar Sadeghi, Eduardo D. Sontag, "Long-Term Regulation of Prolonged Epidemic Outbreaks in Large Populations via Adaptive Control: A Singular Perturbation Approach", IEEE Control Systems Letters 6 (2022), 578–583, <https://doi.org/10.1109/lcsys.2021.3083983>. Published version of arXiv:2103.08488, cited next; locators there refer to the arXiv version.
- M. Ali Al-Radhawi, Mahdiar Sadeghi, Eduardo D. Sontag, "Long-term regulation of prolonged epidemic outbreaks in large populations via adaptive control: a singular perturbation approach", arXiv:2103.08488 (2021), Section 4.3, Proposition 3, <https://doi.org/10.48550/arXiv.2103.08488>.
