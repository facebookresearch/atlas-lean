# Sufficient conditions for the increasing ratio condition

In [monopoly third-degree discrimination in two markets](third-degree-discrimination-in-two-markets.md), fix one market
and drop its index: interval $J$, demand $q$, profit function $\pi$, elasticity $\varepsilon$, Lerner index $L$,
convexity $\alpha$ of direct demand, [curvature of inverse demand](curvature-of-inverse-demand.md) $\sigma$, and the
welfare-to-curvature ratio $z$ of the [increasing ratio condition](increasing-ratio-condition.md). Then:

1. on $J$, $z(p) = (p - c)/d(p)$ with $d(p) = 2 + (p - c)\,q''(p)/q'(p) > 0$; and at $p > 0$,
   $d(p) = 2 - L(p)\alpha(p) = 2 - L(p)\varepsilon(p)\sigma(p)$;
2. if the absolute curvature of direct demand $-q''/q' = \alpha/p$ is non-decreasing on $J$, then $z$ is increasing
   on $J$;
3. on $J_c = J \cap (c, \infty)$: if $L\alpha$ is differentiable on $J_c$ with positive derivative, then $z$ is increasing
   on $J_c$; and when $c > 0$ and $\alpha$ is positive, differentiable and non-decreasing on $J_c$, $L\alpha$ has positive
   derivative there;
4. at every $p \in J_c$, $\frac{d}{dp}(L\varepsilon)(p)$ has the sign of $1 + L(p)\varepsilon(p)(1 - \sigma(p))$,
    which is positive when $\sigma(p) \le 1$; so if $\sigma$ is positive and non-decreasing on $J_c$ with $\sigma \le 1$, then $z$ is
    increasing on $J_c$;

5. for the generic demand with constant $\sigma > 1$ of
   [sufficient conditions for a strictly concave monopoly profit function](sufficient-conditions-for-a-strictly-concave-profit-function.md),
   $L\varepsilon$ has positive derivative at the prices of its domain above $c$ if and only if $c > a$;
6. if $c \in J$ and $q''$ is continuous at $c$, then $z$ is differentiable at $c$ with $z'(c) = 1/2$;
7. for the generic demand with constant $\sigma < 0$ and $a > c$, $z > 0$ on $(c, a)$ and $z(p) \to 0$ as $p \to a$, so $z$ is not
   increasing on $(c, a)$.

**Part 1.** $\pi''(p) = q'(p)\,d(p)$ with $\pi'' < 0$ and $q' < 0$, so $d > 0$, and $z = (p - c)q'/\pi'' = (p - c)/d$. At $p > 0$,
$(p - c)q''/q' = -L\alpha$ and $\alpha = \varepsilon\sigma$ by the curvature page. **Part 2.** For $x < y$ in $J$,

$$z(y) - z(x) = \frac{2(y - x) + (x - c)(y - c)\bigl(a(y) - a(x)\bigr)}{d(x)\,d(y)}, \qquad a = -q''/q'.$$

If $x$ and $y$ lie on the same side of $c$ (or one equals $c$), the second term of the numerator is $\ge 0$, so $z(y) > z(x)$. If
$x < c < y$, then $z(x) < 0 < z(y)$ directly. **Part 3.** A positive derivative makes $L\alpha$ non-decreasing on $J_c$ by the
mean value theorem. Then $z = (p - c)/(2 - L\alpha)$ has a positive, strictly increasing numerator and a positive,
non-increasing denominator, so $z$ is increasing. For the second claim, $L = 1 - c/p$ has $L' = c/p^2 > 0$ and $L > 0$ on
$J_c$, so $(L\alpha)' = (c/p^2)\alpha + L\alpha' > 0$ because $\alpha > 0$ and $\alpha' \ge 0$. **Part 4.** $L\varepsilon = -(p - c)q'/q$,
so

$$\frac{d}{dp}(L\varepsilon) = -q'/q - (p - c)\bigl(q''/q - (q'/q)^2\bigr) = (-q'/q)\bigl(1 + (p - c)q''/q' - (p - c)q'/q\bigr),$$

and
$(p - c)q''/q' = -L\varepsilon\sigma$, $-(p - c)q'/q = L\varepsilon$, so

$$\frac{d}{dp}(L\varepsilon) = (-q'/q)\bigl(1 + L\varepsilon(1 - \sigma)\bigr),$$

whose sign is that of $1 + L\varepsilon(1 - \sigma)$ because $-q'/q > 0$; also $L\varepsilon > 0$ on $J_c$. By the
mean value theorem $L\varepsilon$ is then strictly increasing, and $L\alpha = L\varepsilon\,\sigma$ is non-decreasing as a product of
non-negative non-decreasing functions; then $z$ is increasing by the numerator and denominator argument of part 3. **Part 5.** With $u = (1 - \sigma)(a - p) > 0$ (here $p > a$),
$L\varepsilon = (p - c)/u$ by the computation on the concavity page, and its derivative is $(1 - \sigma)(a - c)/u^2$, positive exactly
when $a < c$ because $1 - \sigma < 0$. **Part 6.** $z(c) = 0$ and, for $p \ne c$ near $c$, $(z(p) - z(c))/(p - c) = 1/d(p) \to 1/d(c) = 1/2$,
since $d$ is continuous at $c$. **Part 7.** On $(c, a)$, $u = (1 - \sigma)(a - p) > 0$ and
$z(p) = (p - c)\,u/\bigl(2u - \sigma(p - c)\bigr)$, with numerator and denominator positive; as $p \to a$ the numerator tends to $0$ and
the denominator to $-\sigma(a - c) > 0$. So for any $x \in (c, a)$ there are $y \in (x, a)$ with $z(y) < z(x)$.

## Depends on

- [Increasing ratio condition](increasing-ratio-condition.md)
- [Curvature of inverse demand in third-degree discrimination](curvature-of-inverse-demand.md)
- [Sufficient conditions for a strictly concave monopoly profit function](sufficient-conditions-for-a-strictly-concave-profit-function.md)

## Proof depends on

- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/rolle-s-theorem-and-the-mean-value-theorem/mean-value-theorem.md)

## Sources

- I. Aguirre, S. Cowan and J. Vickers, "Monopoly price discrimination and demand curvature", *American Economic Review* 100(4):1601–1615, 2010, <https://doi.org/10.1257/aer.100.4.1601>, Appendix, part B (the three expressions for
  $z(p)$; "$z(p)$ is seen to be increasing if the absolute curvature of direct demand, $\alpha/p \equiv -q''/q'$, is
  non-decreasing in $p$"; "$z(p)$ is increasing if $\frac{d}{dp}(L\alpha) > 0$ … if $\alpha$ is non-decreasing in $p$ and is
  positive then $\frac{d}{dp}(L\alpha) > 0$"; "If $\sigma$ is positive and non-decreasing, and $\frac{d}{dp}(L\eta) > 0$, then $z(p)$ is
  increasing … Differentiating $L\eta$ … gives $\frac{d}{dp}(L\eta)$ the sign of $1 + (1 - \sigma)L\eta$, which is positive if
  (but not only if) $\sigma \le 1$. For constant $\sigma > 1$ … $\frac{d}{dp}(L\eta) > 0$ if and only if
  $c > a$"; "The derivative of $z(p)$ evaluated at $c$ is 0.5"; "When $\sigma$ is constant and negative $z(p)$ is increasing when
  prices are close to marginal cost but is decreasing at high enough prices"). The source writes $\eta$ for the
  elasticity. This page states parts 3 and 4 on the prices above cost, adds $c > 0$ and the differentiability of $\alpha$ to the
  second claim of part 3, adds the continuity of $q''$ at $c$ for part 6, and states the last claim as the failure of
  monotonicity on $(c, a)$. Not stated here: the equivalence of part 2's condition with log-concavity of $-q'$, and the
  source's lists of distribution families satisfying each condition.
  Checked against the authors' accepted manuscript (Oxford University Research Archive); proposition and equation
  numbering as there.
