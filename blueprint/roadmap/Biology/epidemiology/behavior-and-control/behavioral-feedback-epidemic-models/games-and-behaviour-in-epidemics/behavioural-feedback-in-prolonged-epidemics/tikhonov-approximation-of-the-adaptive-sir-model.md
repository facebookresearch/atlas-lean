# Tikhonov approximation of the adaptive SIR model

This page concerns how well the reduced (fast) system, with the susceptibles frozen, approximates the full SIR model with adaptive contact rate in a large population over a finite window of slow time.

**Setting.** In an SIR epidemic in a large population, with $S$ susceptibles, $I$ infectives, intrinsic infection rate $c > 0$ and removal rate $\gamma > 0$, let the contact rate $\beta(t)$ respond to prevalence: society relaxes towards a desired rate that falls as infections rise,

$$\dot S = -c\,\beta S I, \qquad \dot I = c\,\beta S I - \gamma I, \qquad \dot\beta = -\alpha\big(g(\beta) - h(uI)\big),$$

where $\alpha > 0$ is the adaptation speed, $u > 0$ is a control "knob" scaling the perceived severity of the disease, and (A1) $g, h$ are $C^1$, (A2) $h$ is positive and strictly decreasing, (A3) $g$ is nonnegative and strictly increasing (on $[0,\infty)$). When susceptibles are many times more numerous than infectives, write $S = \tilde S/\varepsilon$ with a small parameter $0 < \varepsilon \ll 1$, and $\tilde c = c/\varepsilon$, so that $c\,S = \tilde c\,\tilde S$. The full model then reads

$$\dot{\tilde S} = -\varepsilon\,\tilde c\,\beta\,\tilde S\,I, \qquad \dot I = \tilde c\,\beta\,\tilde S\,I - \gamma I, \qquad \dot\beta = -\alpha\big(g(\beta) - h(uI)\big).$$

So $\tilde S$ is slow and, on the fast time scale with $c_s = c\,S$ frozen, the dynamics reduce to the fast system

$$\dot I = c_s\,\beta I - \gamma I, \qquad \dot\beta = -\alpha\big(g(\beta) - h(uI)\big).$$

Assume (A4) $g(\gamma/c_s)$ lies in the interior of the range of $h$. Then the fast system has the positive steady state $(I_e,\beta_e) = \big(h^{-1}(g(\gamma/c_s))/u,\ \gamma/c_s\big)$, where $h^{-1}$ is the inverse function of $h$. This state is the quasi-steady state of the full model for the current value of $\tilde S$. When $g'(\gamma/c_s) > 0$ and $h'(uI_e) < 0$, with $g'$, $h'$ the derivatives of $g$, $h$, it is locally exponentially stable. Slow time is $\tau = \varepsilon t$, and a finite slow-time window is an interval $0 \le \tau \le T$ with $T > 0$. A difference is $O(\varepsilon)$ when it is bounded by a constant times $\varepsilon$, uniformly on the window, for all small enough $\varepsilon > 0$.

**Theorem.** Assume (A1)–(A4), $g'(\gamma/c_s) > 0$ and $h'(uI_e) < 0$. Then, by Tikhonov's theorem (which needs that exponential stability), on any finite slow-time window the full model stays within $O(\varepsilon)$ of the fast system tracking this quasi-steady state while the slow variable $\tilde S$ decreases at rate $\tilde c\,\beta_e\,\tilde S\,I_e$.

## Expansion

The derivative conditions are part of the hypotheses because Tikhonov's theorem needs the quasi-steady state to be exponentially stable, and (A1)–(A4) alone do not give that exponential stability. The cited source states this approximation under (A1)–(A4) alone, and this page adds the two derivative conditions. The model explains long plateaus of prevalence in prolonged outbreaks: susceptible depletion is slow, and behavioural feedback holds the epidemic near criticality.

## Sources

- M. Ali Al-Radhawi, Mahdiar Sadeghi, Eduardo D. Sontag, "Long-Term Regulation of Prolonged Epidemic Outbreaks in Large Populations via Adaptive Control: A Singular Perturbation Approach", IEEE Control Systems Letters 6 (2022), 578–583, <https://doi.org/10.1109/lcsys.2021.3083983>. Published version of arXiv:2103.08488, cited next; locators there refer to the arXiv version.
- M. Ali Al-Radhawi, Mahdiar Sadeghi, Eduardo D. Sontag, "Long-term regulation of prolonged epidemic outbreaks in large populations via adaptive control: a singular perturbation approach", arXiv:2103.08488 (2021), Section 3.3, Proposition 2 (Tikhonov's Theorem), <https://doi.org/10.48550/arXiv.2103.08488>.
