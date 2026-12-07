# The inverse Euler equation implies a downward intertemporal wedge

In the [disability insurance problem with private disability](disability-insurance-problem-with-private-disability.md), let $(c, l, x)$ solve the program (P) at an interior
optimum with all consumptions positive, and let $t < T$ be a period with $0 < p_{t+1} < 1$. Then

$$u'(c_t) < p_{t+1}\,u'(c_{t+1}) + (1 - p_{t+1})\,u'(x^{t+1}_{t+1}):$$

the marginal utility of consumption today is below the expected marginal utility tomorrow, so the able agent would like to save more at
the interest rate $R = 1/\beta - 1$ than the allocation lets him.

## Proof

At such an optimum the inverse Euler equation

$$\frac{1}{u'(c_t)} = \frac{p_{t+1}}{u'(c_{t+1})} + \frac{1 - p_{t+1}}{u'(x^{t+1}_{t+1})}$$

holds and $c_{t+1} > x^{t+1}_{t+1}$ (the source's Proposition 1, part 2, and its Section III). Write $p = p_{t+1}$, $a = u'(c_{t+1}) > 0$ and
$b = u'(x^{t+1}_{t+1}) > 0$; $a \ne b$ because $u'$ is strictly decreasing. Then

$$(p a + (1 - p) b)(p/a + (1 - p)/b) = p^2 + (1 - p)^2 + p(1 - p)(a/b + b/a),$$

and $a/b + b/a - 2 = (a - b)^2/(ab) > 0$, so the product exceeds
$p^2 + (1 - p)^2 + 2p(1 - p) = 1$ because $p(1 - p) > 0$. By the inverse Euler equation, $p/a + (1 - p)/b = 1/u'(c_t) > 0$, so
$p a + (1 - p) b > u'(c_t)$.

## Depends on

- [The disability insurance problem with private disability](disability-insurance-problem-with-private-disability.md)

## Proof depends on

None yet linked: the proof uses Proposition 1 (part 2) of Golosov and Tsyvinski (2006) (the inverse Euler equation and $c_{t+1} > x^{t+1}_{t+1}$ at an interior optimum of (P)), which is not yet a page in the graph.

## Expansion

- Add a planned page stating Golosov and Tsyvinski (JPE 114(2), 2006), Section III, Proposition 1 (part 2) — the inverse Euler equation $\frac{1}{u'(c_t)} = \frac{p_{t+1}}{u'(c_{t+1})} + \frac{1 - p_{t+1}}{u'(x^{t+1}_{t+1})}$ and $c_{t+1} > x^{t+1}_{t+1}$ at an interior optimum of (P) — and link it under `## Proof depends on`.

## Sources

- Mikhail Golosov and Aleh Tsyvinski, "Designing Optimal Disability Insurance: A Case for Asset Testing", *Journal of Political Economy* 114(2) (2006), 257–279, <https://doi.org/10.1086/500549>, Section III, Corollary 1 (inequality (3)) and the inverse Euler equation of Proposition 1, part 2. Stated, as in the source, for an optimum of (P), assumed interior with positive consumptions; the source derives it from Proposition 1 by
  Jensen's inequality, and this page by the arithmetic-harmonic mean inequality. Proposition 1 is cited, not stated on a page.
  Version read: the publisher-typeset article (header "Journal of Political Economy, 2006, vol. 114, no. 2", from page 257).
