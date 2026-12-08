# Large firms do not evade taxes in the random shock model

In the [random shock model of collusive tax evasion](random-shock-model-of-collusive-tax-evasion.md), let
$(w, \bar w)$ be a cooperative solution. Then $\bar w_n \le w_n$ for every $n$ (over-reporting never pays), and

1. if $(1 - \varepsilon)^N < \theta / (1 + \theta)$, there is no evasion: $\bar w = w$;
2. if $(1 - \varepsilon)^N > \theta / (1 + \theta)$, evasion is complete: $\bar w = 0$;
3. if $\varepsilon > 0$, then with $\bar N = \log(\theta / (1 + \theta)) / \log(1 - \varepsilon)$, a firm with $N > \bar N$
   employees does not evade.

With $\varepsilon = 0$ (employees committed never to reveal the records), the second case always applies and no tax is
paid.

This page states cases 1 and 3 with strict inequalities ($(1 - \varepsilon)^N < \theta / (1 + \theta)$ and $N > \bar N$) where Proposition 2 of the source has "$\le$" and "$N \ge \bar N$".

Proof: employee $n$'s payoff $y_n$ depends only on $n$'s own pair $(w_n, \bar w_n)$, so changing $\bar w_n$ alone changes no other
payoff and leaves $\sum_n w_n = W$ and nonnegativity intact. If $\bar w_n > w_n$, lowering $\bar w_n$ to $w_n$ raises $y_n$ by
$\tau(\bar w_n - w_n) > 0$. If $(1 - \varepsilon)^N < \theta/(1 + \theta)$ and $\bar w_n < w_n$, raising $\bar w_n$ to $w_n$ raises $y_n$ by
$\tau(w_n - \bar w_n)[(1 + \theta)(1 - (1 - \varepsilon)^N) - 1] > 0$. If $(1 - \varepsilon)^N > \theta/(1 + \theta)$ and $0 < \bar w_n \le w_n$, lowering
$\bar w_n$ to $0$ raises $y_n$ by $\tau\bar w_n[1 - (1 + \theta)(1 - (1 - \varepsilon)^N)] > 0$. Each move keeps every participation constraint
(it only raises $y_n$) and raises $Y$, which a cooperative solution excludes; this gives cases 1 and 2 and $\bar w_n \le w_n$. Case 3
follows from case 1, since $\log(1 - \varepsilon) < 0$ makes $N > \bar N$ equivalent to $(1 - \varepsilon)^N < \theta/(1 + \theta)$.

## Depends on

- [The random shock model of collusive tax evasion in a firm](random-shock-model-of-collusive-tax-evasion.md)

## Proof depends on

None beyond the model; the proof on this page compares each employee's payoff before and after a change in that employee's report.

## Sources

- Henrik Jacobsen Kleven, Claus Thustrup Kreiner and Emmanuel Saez, "Why Can Modern Governments Tax So Much? An Agency Model of Firms as Fiscal Intermediaries", *Economica* 83(330) (2016), 219–246, <https://doi.org/10.1111/ecca.12182>, Section 4: Proposition 1 (complete evasion under commitment) and Proposition 2 with its proof, equation (1).
  Source version: the authors' accepted version ("Article (Accepted version)", refereed), London School of Economics Research Online eprint 66114, <https://eprints.lse.ac.uk/66114/>; the section, proposition and equation locators above were read there.
