# Large firms do not evade taxes in the random shock model

In the [random shock model of collusive tax evasion](random-shock-model-of-collusive-tax-evasion.md), let
$(w, \bar w)$ be a cooperative solution at which the participation constraints do not bind. Then $\bar w_n \le w_n$ for every $n$ (over-reporting never pays), and

1. if $(1 - \varepsilon)^N < \theta / (1 + \theta)$, there is no evasion: $\bar w = w$;
2. if $(1 - \varepsilon)^N > \theta / (1 + \theta)$, evasion is complete: $\bar w = 0$;
3. if $\varepsilon > 0$, then with $\bar N = \log(\theta / (1 + \theta)) / \log(1 - \varepsilon)$, a firm with $N > \bar N$
   employees does not evade.

With $\varepsilon = 0$ (employees committed never to reveal the records), the second case always applies and no tax is
paid. When $(1 - \varepsilon)^N = \theta/(1 + \theta)$ the total surplus does not depend on reports below true wages.

This statement departs from the printed Proposition 2 in two places: the source states case 1 with "$\le$", which fails at
equality, where every report between $0$ and $w_n$ is optimal; and the source does not assume slack participation constraints,
without which a report could be held at an interior value to transfer surplus between employees.

Proof: for $\bar w_n < w_n$, $\partial Y / \partial \bar w_n = \tau\,[-1 + (1 + \theta)(1 - (1 - \varepsilon)^N)]$, whose
sign is that of $\theta/(1 + \theta) - (1 - \varepsilon)^N$; for $\bar w_n > w_n$, $\partial Y / \partial \bar w_n = -\tau < 0$.
Since $Y$ is piecewise linear in each report and the participation constraints are slack, a report strictly inside a
region where this slope is nonzero could be moved to raise $Y$; so each report sits at $w_n$ or at $0$ as stated.

## Depends on

- [The random shock model of collusive tax evasion in a firm](random-shock-model-of-collusive-tax-evasion.md)

## Proof depends on

None beyond the model; the proof on this page uses only the sign of the derivative of total surplus in each report.

## Sources

- Henrik Jacobsen Kleven, Claus Thustrup Kreiner and Emmanuel Saez, "Why Can Modern Governments Tax So Much? An Agency Model of Firms as Fiscal Intermediaries", *Economica* 83(330) (2016), 219–246, <https://doi.org/10.1111/ecca.12182>, Section 4: Proposition 1 (complete evasion under commitment) and Proposition 2 with its proof, equation (1).
  The source states case 1 with a weak inequality; at equality the surplus is flat in the reports, so this page states
  the strict cases and the tie separately. The source's proof argues from the sign of (1) alone; the slack participation
  constraints that argument uses are stated here as a hypothesis.
