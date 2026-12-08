# The random shock model of collusive tax evasion in a firm

A firm has $N \ge 1$ risk-neutral employees who share a total wage bill $W > 0$. Wages and profits are taxed at the
same flat rate $\tau > 0$, so profits can be treated as one more wage. The employees agree cooperatively on true
wages $w = (w_1, \dots, w_N)$ with $\sum_n w_n = W$ and on wage reports $\bar w = (\bar w_1, \dots, \bar w_N)$, with
$w_n, \bar w_n \ge 0$; taxes are paid on the reports. Each employee independently reveals the true business records
to the government with probability $\varepsilon \in [0, 1)$; if anyone does, the government audits, recovers the evaded
tax and charges a fine of $\theta > 0$ times the evaded tax to each employee caught evading. Employee $n$'s expected
payoff is

$$y_n = w_n - \tau\,\bar w_n - \big(1 - (1 - \varepsilon)^N\big)\,\tau\,(1 + \theta)\,(w_n - \bar w_n)^+ .$$

Given outside options $\bar y_1, \dots, \bar y_N$, a *cooperative solution* is a pair $(w, \bar w)$ that maximizes total
expected surplus $Y = \sum_n y_n$ subject to $\sum_n w_n = W$, nonnegativity and the participation constraints
$y_n \ge \bar y_n$.

## Depends on

None: the definitions on this page use no other page.

## Proof depends on

None: a definition has no proof.

## Sources

- Henrik Jacobsen Kleven, Claus Thustrup Kreiner and Emmanuel Saez, "Why Can Modern Governments Tax So Much? An Agency Model of Firms as Fiscal Intermediaries", *Economica* 83(330) (2016), 219–246, <https://doi.org/10.1111/ecca.12182>, Section 4.1 (setup) and Section 4.2 (the random shock model and the cooperative solution).
  Source version: the authors' accepted version ("Article (Accepted version)", refereed), London School of Economics Research Online eprint 66114, <https://eprints.lse.ac.uk/66114/>; the section, proposition and equation locators above were read there.
