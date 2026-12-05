# Kosambi's map function solves Kosambi's differential equation

[Kosambi's map function](kosambi.md) $r_K(d) = \frac12\tanh(2d)$ satisfies

$$r_K'(d) = 1 - 4r_K(d)^2 \qquad (d \ge 0),$$

the derivative at $d = 0$ being taken from the right.

## Depends on

- [Kosambi's map function](kosambi.md)

## Remarks

Kosambi writes the recombination fraction $y = f(x)$ of an interval of map distance $x$ and supposes, for adjacent
intervals, the functional relation $f(x + h) = f(x) + f(h) - pf(x)f(h)$ (1), with $f(x)/x \to 1$ as $x \to 0$ and
an unspecified function $p$ that increases from $0$ to $2$; taking limits as $h \to 0$ and assuming that $f$ has a
derivative gives $f'(x) = 1 - pf(x)$, or $dy/dx = 1 - py$ (3), following Haldane (p. 172). He takes $p = 4y$,
the simplest function linear in $x$ and $y$ taking the values $0$ and $2$ at the two ends of the range of $y$, as
no recombination value can exceed $50\,\%$, which gives $dy/dx = 1 - 4y^2$ (5) (p. 172); this integrates to
$2y = \tanh 2x$ (6) (p. 173). Zhao and Speed, letting $h \to 0$ in their coincidence coefficient
$C(d, h) = \{M(d) + M(h) - M(d + h)\}/(2M(d)M(h))$ for a map function $r = M(d)$ and assuming
$\lim_{h \to 0} M(h)/h = 1$, obtain $M'(d) = 1 - 2C(d)M(d)$ (1), and note that different choices of $C(d)$ lead to
different map functions (p. 1369).

## Proof sketch

Derived here. Since $\tanh$ is differentiable on $\mathbb R$ with $\tanh' = 1 - \tanh^2$,
$r_K'(d) = \frac12 \cdot 2\bigl(1 - \tanh^2(2d)\bigr) = 1 - 4r_K(d)^2$ for every $d$, and at $d = 0$ the derivative
from the right is this derivative.

## Expansion

The following are derived here, not stated in the sources.

- With $r_K(0) = \frac12\tanh 0 = 0$, $r_K$ is the only solution of the initial value problem: if $r$ is continuous
  on $[0, D)$, differentiable on $(0, D)$, with $r(0) = 0$ and $r'(d) = 1 - 4r(d)^2$ for $0 < d < D$, then
  $r = r_K$ on $[0, D)$. Indeed $e = r - r_K$ satisfies $e' = -4(r + r_K)e$ on $(0, D)$; with
  $g(d) = 4\int_0^d (r + r_K)$, the derivative of $e\,e^{g}$ vanishes on $(0, D)$, so $e\,e^{g}$ is constant there,
  and by continuity at $0$ the constant is $e(0) = 0$.
- Zhao and Speed's (1) becomes Kosambi's (5) for $C(d) = 2M(d)$, so Kosambi's $p$ in (3) plays the role of $2C$.
  With constant $p = 2$, that is $C = 1$, the equation $r' = 1 - 2r$ with $r(0) = 0$ is solved by
  [Haldane's map function](haldane.md), $r(d) = (1 - e^{-2d})/2$, whose derivative is $e^{-2d} = 1 - 2r(d)$.

## Sources

- D. D. Kosambi, "The estimation of map distances from recombination values", *Annals of Eugenics* 12 (1944),
  172–175, <https://doi.org/10.1111/j.1469-1809.1943.tb02321.x>: p. 172, the relation (1), the condition
  $f(x)/x \to 1$, the equation (3) and its specialization (5) with $p = 4y$; p. 173, the solution (6).
- H. Zhao and T. P. Speed, "On genetic map functions", *Genetics* 142 (1996), 1369–1377,
  <https://doi.org/10.1093/genetics/142.4.1369>: p. 1369, the coincidence coefficient $C(d, h)$ and equation (1).
