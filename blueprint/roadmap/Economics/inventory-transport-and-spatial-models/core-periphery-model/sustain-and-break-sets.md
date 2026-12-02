# Sustain and break sets, and the sustain point comes first

In [Krugman's core–periphery model](krugman-core-periphery-model.md), fix $\mu$ and $\sigma$ with the no-black-hole condition $\theta = \mu\sigma/(\sigma - 1) < 1$, let $x = (1 - \mu)/(1 + \mu)$, and let the trade freeness $\phi = T^{1-\sigma}$ range over $(0, 1)$. Put $\phi^{\mathrm{break}} = x(1 - \theta)/(1 + \theta)$ and $k(\phi) = (1 + x)\phi^{1-\theta} - \phi^2 - x$.

**Theorem.**

1. *(Sustain point.)* $k$ has exactly one zero $\phi^{\mathrm{sust}}$ in $(0, 1)$; $k < 0$ on $(0, \phi^{\mathrm{sust}})$, $k > 0$ on $(\phi^{\mathrm{sust}}, 1)$, and $\phi^{\mathrm{sust}} < \sqrt{\phi^{\mathrm{break}}}$. Consequently the set of $\phi \in (0, 1)$ at which, at $\lambda = 0$, $v_1 \le v_2$ is $[\phi^{\mathrm{sust}}, 1)$, and $v_1 < v_2$ there exactly when $\phi > \phi^{\mathrm{sust}}$.
2. *(Break set.)* The set of $\phi \in (0, 1)$ at which $d(v_1 - v_2)/d\lambda \ge 0$ at $\lambda = 1/2$ is $[\phi^{\mathrm{break}}, 1)$.
3. *(Ranking.)* $\phi^{\mathrm{sust}} < \phi^{\mathrm{break}}$.

**Proof.** (1) Let $\ln h(\phi) = \ln(\phi^2 + x) - (1 - \theta)\ln\phi - \ln(1 + x)$. Then $k = (1 + x)\phi^{1-\theta}(1 - h)$, so $k$ has the sign of $-\ln h$. Also

$$\frac{d}{d\phi}\ln h = \frac{2\phi}{\phi^2 + x} - \frac{1 - \theta}{\phi} = \frac{(1 + \theta)\phi^2 - (1 - \theta)x}{\phi(\phi^2 + x)},$$

which is negative on $(0, \phi^*)$ and positive on $(\phi^*, \infty)$, where $\phi^* = \sqrt{\phi^{\mathrm{break}}} \in (0, 1)$. Since $\ln h(1) = 0$, $\ln h < 0$ on $[\phi^*, 1)$. As $\phi \to 0^+$, $\ln h \to +\infty$. So by the intermediate value theorem and strict monotonicity, $\ln h$ has exactly one zero $\phi^{\mathrm{sust}} \in (0, \phi^*)$, is positive before it and negative after it on $(0, 1)$. The consequence follows from part 1 of [break and sustain points](break-and-sustain-points.md).

(2) By part 3 of [behavior near the symmetric steady state](behavior-near-the-symmetric-steady-state.md).

(3) Fix $x$. For $\tau \in [0, 1)$ let $\Gamma(\tau) = \ln h_\tau(\phi_b(\tau))$, where $h_\tau$ is $h$ with $\theta$ replaced by $\tau$ and $\phi_b(\tau) = x(1 - \tau)/(1 + \tau)$. Then $\Gamma(0) = \ln\bigl((x^2 + x)/(x(1 + x))\bigr) = 0$. Using $\phi_b'(\tau) = -2x/(1 + \tau)^2$ and writing $D = x(1 - \tau)^2 + (1 + \tau)^2$,

$$\Gamma'(\tau) = -\frac{4x(1 - \tau)}{(1 + \tau)D} + \ln\frac{x(1 - \tau)}{1 + \tau} + \frac{2}{1 + \tau},$$

and differentiating once more and collecting terms,

$$\Gamma''(\tau) = \frac{4\,\bigl[2x(1 - \tau^2) - x^2(1 - \tau)^3 - (1 + \tau)^3\bigr]}{(1 - \tau)(1 + \tau)D^2}.$$

The bracket is $-\bigl[(1 - \tau)^3x^2 - 2(1 - \tau)(1 + \tau)x + (1 + \tau)^3\bigr]$. As a quadratic in $x$, the expression inside has positive leading coefficient and real roots $(1 + \tau)(1 \pm \tau)/(1 - \tau)^2$; the smaller root is $(1 + \tau)/(1 - \tau) \ge 1 > x$. So it is positive at $x$, and $\Gamma'' < 0$ on $[0, 1)$. Also $\Gamma'(0) = g_0(x) := 2(1 - x)/(1 + x) + \ln x$, where $g_0(1) = 0$ and $g_0'(x) = (1 - x)^2/\bigl(x(1 + x)^2\bigr) > 0$ for $x \in (0, 1)$; so $g_0(x) < 0$. Hence $\Gamma' < \Gamma'(0) < 0$ on $(0, 1)$, and by the mean value theorem $\Gamma(\theta) < \Gamma(0) = 0$. Thus $\ln h(\phi^{\mathrm{break}}) < 0$. Since $\ln h \ge 0$ on $(0, \phi^{\mathrm{sust}}]$ and $\phi^{\mathrm{break}} \in (0, 1)$, it follows that $\phi^{\mathrm{break}} > \phi^{\mathrm{sust}}$.

## Depends on

- [Krugman's core–periphery model](krugman-core-periphery-model.md)

## Proof depends on

- [Break and sustain points of the core–periphery model](break-and-sustain-points.md)
- [Behavior near the symmetric steady state](behavior-near-the-symmetric-steady-state.md)
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)
- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)

## Sources

- F. Robert-Nicoud, "The structure of simple ‘New Economic Geography’ models (or, On identical twins)", *Journal of Economic Geography* 5(2):201–234, 2005, <https://doi.org/10.1093/jnlecg/lbh037>: Section 4.3, (37)–(46) and Lemma 5, pp. 221–224 (the sets are compact; $h$ "has a unique minimum at $\sqrt{\phi^{\mathrm{break}}}$" and a unique root $\phi^{\mathrm{sust}}$ between zero and unity); Section 4.5, the proof of Proposition 5, (47)–(50), pp. 225–226 ($G(\theta, x) = \ln h(\phi^{\mathrm{break}}) \le 0$ by concavity in $\theta$ and the sign of $g_0$). **Disclosures:**
  - The published sets are subsets of $[0, 1]$. This page states their intersections with $(0, 1)$, the trade-freeness range of the model; the closures in $[0, 1]$ are the compact intervals $[\phi^{\mathrm{sust}}, 1]$ and $[\phi^{\mathrm{break}}, 1]$.
  - Part 1 uses only the sign of $d\ln h/d\phi$.
  - In part 3 the concavity in $\tau$ and the sign of $g_0$ are verified here directly (by monotonicity of $g_0$), and the inequality is strict.

  Read in the published version.
