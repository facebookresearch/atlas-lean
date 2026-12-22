# Sustain and break sets, and the sustain point comes first

In [Krugman's core–periphery model](krugman-core-periphery-model.md), fix $\mu$ and $\sigma$ with the no-black-hole condition $\theta = \mu\sigma/(\sigma - 1) < 1$, let $x = (1 - \mu)/(1 + \mu)$, and let the trade freeness $\phi = T^{1-\sigma}$ range over $(0, 1)$. Put $\phi^{\mathrm{break}} = x(1 - \theta)/(1 + \theta)$ and $k(\phi) = (1 + x)\phi^{1-\theta} - \phi^2 - x$.

**Theorem.**

1. *(Sustain point.)* $k$ has exactly one zero $\phi^{\mathrm{sust}}$ in $(0, 1)$; $k < 0$ on $(0, \phi^{\mathrm{sust}})$, $k > 0$ on $(\phi^{\mathrm{sust}}, 1)$. Consequently the set of $\phi \in (0, 1)$ at which, at $\lambda = 0$, $v_1 \le v_2$ is $[\phi^{\mathrm{sust}}, 1)$, and $v_1 < v_2$ there exactly when $\phi > \phi^{\mathrm{sust}}$.
2. *(Break set.)* The set of $\phi \in (0, 1)$ at which $d(v_1 - v_2)/d\lambda \ge 0$ at $\lambda = 1/2$ is $[\phi^{\mathrm{break}}, 1)$.
3. *(Ranking.)* $\phi^{\mathrm{sust}} < \phi^{\mathrm{break}}$.


## Depends on

- [Krugman's core–periphery model](krugman-core-periphery-model.md)

## Proof depends on

- [Break and sustain points of the core–periphery model](break-and-sustain-points.md)
- [Behavior near the symmetric steady state](behavior-near-the-symmetric-steady-state.md)
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Sources

- F. Robert-Nicoud, "The structure of simple ‘New Economic Geography’ models (or, On identical twins)", *Journal of Economic Geography* 5(2):201–234, 2005, <https://doi.org/10.1093/jnlecg/lbh037>: Section 4.3, (37)–(46) and Lemma 5, pp. 221–224 (the sets are compact; $h$ "has a unique minimum at $\sqrt{\phi^{\mathrm{break}}}$" and a unique root $\phi^{\mathrm{sust}}$ between zero and unity); Section 4.5, the proof of Proposition 5, (47)–(50), pp. 225–226 ($G(\theta, x) = \ln h(\phi^{\mathrm{break}}) \le 0$ by concavity in $\theta$ and the sign of $g_0$). **Disclosures:**
  - The published sets are subsets of $[0, 1]$. This page states their intersections with $(0, 1)$, the trade-freeness range of the model; the closures in $[0, 1]$ are the compact intervals $[\phi^{\mathrm{sust}}, 1]$ and $[\phi^{\mathrm{break}}, 1]$.

  Read in the published version.
