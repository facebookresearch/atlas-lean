# Fold-change detection in adaptive SIR

This page concerns how the contact rate of the reduced adaptive SIR system responds to a step change in the perception parameter $u$, and on what feature of the step that response depends.

**Setting.** In an SIR epidemic in a large population, with $S$ susceptibles, $I$ infectives, intrinsic infection rate $c > 0$ and removal rate $\gamma > 0$, let the contact rate $\beta(t)$ respond to prevalence: society relaxes towards a desired rate that falls as infections rise,

$$\dot S = -c\,\beta S I, \qquad \dot I = c\,\beta S I - \gamma I, \qquad \dot\beta = -\alpha\big(g(\beta) - h(uI)\big),$$

where $\alpha > 0$ is the adaptation speed, $u > 0$ is a control "knob" scaling the perceived severity of the disease, and (A1) $g, h$ are $C^1$, (A2) $h$ is positive and strictly decreasing, (A3) $g$ is nonnegative and strictly increasing (on $[0,\infty)$). When susceptibles are many times more numerous than infectives, write $S = \tilde S/\varepsilon$ with a small parameter $0 < \varepsilon \ll 1$. Then $\tilde S$ is slow and, on the fast time scale with $c_s = c\,S$ frozen, the dynamics reduce to

$$\dot I = c_s\,\beta I - \gamma I, \qquad \dot\beta = -\alpha\big(g(\beta) - h(uI)\big).$$

Assume (A4) $g(\gamma/c_s)$ lies in the interior of the range of $h$. Let the reduced system rest at its positive steady state for a constant input $u = \bar u > 0$, and let $u$ then switch to $q\bar u$ for some $q > 0$. With the contact rate $\beta$ as output, the system has the *fold-change detection property* when the output trajectory $\beta(t)$ is the same for every base level $\bar u > 0$, so that it depends only on the fold change $q$.

**Theorem.** Assume (A1)–(A4), and start the reduced system at its positive steady state; with $\beta$ as output the system has the fold-change detection property: its response to a step in $u$ depends only on the ratio of the new to the old value.

## Expansion

Fold-change detection follows from the invariance of the reduced system under $I \mapsto (u_1/u_2) I$, for two base levels $u_1, u_2$ of $u$, because $u$ only enters through the product $uI$.

## Sources

- M. Ali Al-Radhawi, Mahdiar Sadeghi, Eduardo D. Sontag, "Long-Term Regulation of Prolonged Epidemic Outbreaks in Large Populations via Adaptive Control: A Singular Perturbation Approach", IEEE Control Systems Letters 6 (2022), 578–583, <https://doi.org/10.1109/lcsys.2021.3083983>. Published version of arXiv:2103.08488, cited next; locators there refer to the arXiv version.
- M. Ali Al-Radhawi, Mahdiar Sadeghi, Eduardo D. Sontag, "Long-term regulation of prolonged epidemic outbreaks in large populations via adaptive control: a singular perturbation approach", arXiv:2103.08488 (2021), Section 4.2, Theorem 2, <https://doi.org/10.48550/arXiv.2103.08488>.
