# Marginal welfare effect and the welfare-to-curvature ratios

In [discrimination with a bounded price difference](price-difference-constrained-discrimination.md), with weak market
$w$, strong market $s$, interval $J$, profit functions $\pi_k$, consumer surpluses $CS_k$ and $r^* = p_s^* - p_w^*$,
suppose that each $q_k$ is integrable on $[x, \infty)$ for every $x \in J$. Let $p_w(r)$ and $p_s(r)$ be the
[price paths as the price gap is relaxed](price-paths-as-the-price-gap-is-relaxed.md), let $z_w$ and $z_s$ be the
welfare-to-curvature ratios of the [increasing ratio condition](increasing-ratio-condition.md), and put
$W(r) = \sum_k \bigl(CS_k(p_k(r)) + \pi_k(p_k(r))\bigr)$. Then for every $r \in (0, r^*)$, $W$ is differentiable at $r$
and, with $\pi_w''$ evaluated at $p_w(r)$ and $\pi_s''$ at $p_s(r)$,

$$W'(r) = \frac{-\pi_w''\,\pi_s''}{\pi_w'' + \pi_s''}\,\bigl[z_w(p_w(r)) - z_s(p_s(r))\bigr], \qquad
\frac{-\pi_w''\,\pi_s''}{\pi_w'' + \pi_s''} > 0 .$$

The marginal welfare effect of allowing more discrimination has the sign of $z_w(p_w(r)) - z_s(p_s(r))$.

By the [marginal welfare effect of price changes](marginal-welfare-effect-of-price-changes.md), $W'(r) =
\sum_k (p_k(r) - c)\,q_k'(p_k(r))\,p_k'(r)$, and by the definition of $z_k$, $(p - c)\,q_k'(p) = z_k(p)\,\pi_k''(p)$. With
$p_w'(r) = -\pi_s''/(\pi_w'' + \pi_s'')$ and $p_s'(r) = \pi_w''/(\pi_w'' + \pi_s'')$ from the price paths,

$$W'(r) = \bigl(z_s\,\pi_s''\,\pi_w'' - z_w\,\pi_w''\,\pi_s''\bigr)/(\pi_w'' + \pi_s''),$$

which is the formula. Both
$\pi_k'' < 0$, so the numerator $-\pi_w''\pi_s''$ and the denominator $\pi_w'' + \pi_s''$ are negative.

## Depends on

- [Price paths as the price gap is relaxed](price-paths-as-the-price-gap-is-relaxed.md)
- [Marginal welfare effect of price changes and its decomposition](marginal-welfare-effect-of-price-changes.md)
- [Increasing ratio condition](increasing-ratio-condition.md)

## Proof depends on

None.

## Sources

- I. Aguirre, S. Cowan and J. Vickers, "Monopoly price discrimination and demand curvature", *American Economic Review* 100(4):1601–1615, 2010, <https://doi.org/10.1257/aer.100.4.1601>, Section II, equation (5) ("Substituting the
  comparative statics results for prices, (1), into (2) and using (4) gives the marginal welfare effect …
  The marginal welfare effect thus has the same sign as $[z_w(p_w(r)) - z_s(p_s(r))]$"). The source also defines
  one-sided derivatives at $r = 0$ and $r = r^*$; this page states the formula on the open interval.
  Checked against the authors' accepted manuscript (Oxford University Research Archive); proposition and equation
  numbering as there.
