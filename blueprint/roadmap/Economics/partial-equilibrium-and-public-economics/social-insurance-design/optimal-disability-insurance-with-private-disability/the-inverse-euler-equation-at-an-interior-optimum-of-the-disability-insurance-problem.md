# The inverse Euler equation at an interior optimum of the disability insurance problem

In the [disability insurance problem with private disability](disability-insurance-problem-with-private-disability.md), call an allocation $(c, l, x)$
*interior* if $l_t > 0$ for every $t$, suppose $0 < p_s < 1$ for every period $s$ (left implicit in the source), and let $(c, l, x)$ solve the program (P) at an interior optimum with all consumptions positive. Then

1. $c_t > x^t_t$ for every period $t$;
2. for every period $t < T$, the inverse Euler equation holds:

$$\frac{1}{u'(c_t)} = \frac{p_{t+1}}{u'(c_{t+1})} + \frac{1 - p_{t+1}}{u'(x^{t+1}_{t+1})}.$$

## Depends on

- [The disability insurance problem with private disability](disability-insurance-problem-with-private-disability.md)

## Proof depends on

- [Karush–Kuhn–Tucker conditions for inequality constraints](../../../../Analysis/convex-analysis-and-variations/karush-kuhn-tucker-inequality.md)

The source proves both claims by examining the first-order conditions of (P) and states no constraint qualification for them.

## Sources

- Mikhail Golosov and Aleh Tsyvinski, "Designing Optimal Disability Insurance: A Case for Asset Testing", *Journal of Political Economy* 114(2) (2006), 257–279, <https://doi.org/10.1086/500549>, Section III (p. 262): the definition of an interior allocation and the assumption that the optimum is interior, the
  comparison of $c_t$ and $x^t_t$ derived from the first-order conditions, and Proposition 1, part 2.
  The source's words: “We define an allocation […] to be interior if […] for all $t$. […] In the rest of the paper, we assume that the
  optimum is interior.”; “Subtracting the first-order conditions for […] from those for […], we also derive that […] for all $t$.”; and
  “Proposition 1. Suppose that […] solves (P). […] 2. For each period […], the inverse Euler equation holds: […]”. The formulas are
  elided because the only copy read flattens them; they are $(c, l, x)$ and $l_t > 0$; $c_t$ and $x^t_t$, and $c_t > x^t_t$; and
  $(c^*, l^*, x^*)$, $t < T$ and the equation above, written without the stars.
  The page adds that all consumptions are positive, so that $u'$ is defined at them, and that $0 < p_s < 1$ for every $s$, which the source leaves implicit.
  Version read: the publisher-typeset article (header "Journal of Political Economy, 2006, vol. 114, no. 2", from page 257),
  <http://hassler-j.iies.su.se/COURSES/DynPubFin/Papers/GolosowTsyvinskiJPE06.pdf>; its text layer drops the formulas' symbols and the hyphens.
