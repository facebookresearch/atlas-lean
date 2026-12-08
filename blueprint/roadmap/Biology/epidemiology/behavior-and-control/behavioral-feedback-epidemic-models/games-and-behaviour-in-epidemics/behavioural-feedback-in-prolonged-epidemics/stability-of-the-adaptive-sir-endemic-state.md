# Stability of the adaptive SIR endemic state

This page concerns the endemic steady state of the reduced (fast) system of an SIR epidemic whose contact rate adapts to prevalence. It asks where that state lies, whether it is unique, and how stable it is.

**Setting.** In an SIR epidemic in a large population, with $S$ susceptibles, $I$ infectives, intrinsic infection rate $c > 0$ and removal rate $\gamma > 0$, let the contact rate $\beta(t)$ respond to prevalence: society relaxes towards a desired rate that falls as infections rise,

$$\dot S = -c\,\beta S I, \qquad \dot I = c\,\beta S I - \gamma I, \qquad \dot\beta = -\alpha\big(g(\beta) - h(uI)\big),$$

where $\alpha > 0$ is the adaptation speed, $u > 0$ is a control "knob" scaling the perceived severity of the disease, and (A1) $g, h$ are $C^1$, (A2) $h$ is positive and strictly decreasing, (A3) $g$ is nonnegative and strictly increasing (on $[0,\infty)$). When susceptibles are many times more numerous than infectives, write $S = \tilde S/\varepsilon$ with a small parameter $0 < \varepsilon \ll 1$. Then $\tilde S$ is slow and, on the fast time scale with $c_s = c\,S$ frozen, the dynamics reduce to

$$\dot I = c_s\,\beta I - \gamma I, \qquad \dot\beta = -\alpha\big(g(\beta) - h(uI)\big).$$

Assume (A4) $g(\gamma/c_s)$ lies in the interior of the range of $h$. Write $h^{-1}$ for the inverse function of $h$, $g(0)$ for the value of $g$ at $\beta = 0$, and $g'$, $h'$ for the derivatives of $g$, $h$. The open orthant is the set where $I > 0$ and $\beta > 0$.

**Theorem.** Under (A1)–(A4) the reduced system has a unique positive steady state

$$(I_e,\beta_e) = \Big(\frac{h^{-1}\big(g(\gamma/c_s)\big)}{u},\ \frac{\gamma}{c_s}\Big),$$

which, if moreover $g(0) = 0$, is globally asymptotically stable on the open orthant; if moreover $g'(\gamma/c_s) > 0$ and $h'(uI_e) < 0$, it is also locally exponentially stable.

## Expansion

Global stability uses the logarithmic coordinate $p = \log I$, with $p_e = \log I_e$, and a Lyapunov function combining $\int (h(ue^{p_e}) - h(ue^{p}))\,dp$ with $\int (\beta - \beta_e)$-type terms. The Jacobian at the endemic state has characteristic polynomial $\lambda^2 + \alpha g'(\beta_e)\lambda - c_s I_e\alpha u\,h'(uI_e)$, with positive coefficients when $g'(\beta_e) > 0$ and $h'(uI_e) < 0$, so Routh–Hurwitz then gives local exponential stability. If either derivative vanishes, the corresponding coefficient is $0$ and the linearization is not hyperbolic.

The two derivative conditions are needed in the exponential-stability clause, because strict monotonicity of $g$ and $h$ does not give $g'(\beta_e) > 0$ or $h'(uI_e) < 0$. For $g(\beta) = (\beta-1)^3+1$, $h(x) = 2/(1+x)$ and $\gamma/c_s = 1$, (A1)–(A4) hold, while the Jacobian at the endemic state is $\begin{pmatrix}0 & c_s/u\\ -\alpha u/2 & 0\end{pmatrix}$, with purely imaginary eigenvalues. The cited source states the exponential stability under (A1)–(A4) alone, and this page adds the two derivative conditions to that clause.

The condition $g(0) = 0$ is needed in the global clause, because (A1)–(A4) do not keep the open orthant forward invariant. For $c_s = \gamma = \alpha = u = 1$, $g(\beta) = 1 + \beta$ and $h(x) = 3/(1+x)$, all of (A1)–(A4) hold, but the solution from $I = 5$, $\beta = 0.01$ reaches $\beta = 0$ before time $0.03$ and then leaves the orthant. When $g(0) = 0$, at $\beta = 0$ the contact rate grows at rate $\alpha h(uI) > 0$, and the line $I = 0$ is invariant, so the open orthant is forward invariant and the Lyapunov argument applies there. The cited source asserts positivity of the reduced system from (A1)–(A3) alone, and this page adds $g(0) = 0$ to the global clause.

## Sources

- M. Ali Al-Radhawi, Mahdiar Sadeghi, Eduardo D. Sontag, "Long-Term Regulation of Prolonged Epidemic Outbreaks in Large Populations via Adaptive Control: A Singular Perturbation Approach", IEEE Control Systems Letters 6 (2022), 578–583, <https://doi.org/10.1109/lcsys.2021.3083983>. Published version of arXiv:2103.08488, cited next; locators there refer to the arXiv version.
- M. Ali Al-Radhawi, Mahdiar Sadeghi, Eduardo D. Sontag, "Long-term regulation of prolonged epidemic outbreaks in large populations via adaptive control: a singular perturbation approach", arXiv:2103.08488 (2021), Section 3.2, Theorem 1, <https://doi.org/10.48550/arXiv.2103.08488>.
