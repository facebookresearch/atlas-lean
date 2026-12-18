# The quantity-restriction path with constant curvature of inverse demand

In [monopoly third-degree discrimination in two markets](third-degree-discrimination-in-two-markets.md), with interval
$J$, demands $q_k$, profit functions $\pi_k$, consumer surpluses $CS_k$, discriminatory prices $p_1^* \ne p_2^*$, weak
market $w$, strong market $s$ and uniform price $\bar p$, suppose that each $q_k$ is integrable on $[x, \infty)$ for every
$x \in J$ and that the [curvature of inverse demand](curvature-of-inverse-demand.md) $\sigma_k$ is constant on $J$ in
each market. Write the first-order condition for maximizing profit under a limit on how far quantities may move from
their uniform-price levels, taken at quantities $q_k(p_k)$, as

$$m_w(p_w) + m_s(p_s) = 0, \qquad m_k(p) = q_k'(\bar p)\,\frac{\pi_k'(p)}{q_k'(p)} .$$

Then:

1. $\sigma_k < 2$, and $m_k(p) = \pi_k'(\bar p) + q_k'(\bar p)\,(2 - \sigma_k)\,(p - \bar p)$ for $p \in J$;
2. for $p_w \in [p_w^*, \bar p]$ the condition holds with $p_s \in [\bar p, p_s^*]$ exactly when
    $p_s = h(p_w) = \bar p + \kappa\,(\bar p - p_w)$, where

    $$\kappa = \dfrac{q_w'(\bar p)(2 - \sigma_w)}{q_s'(\bar p)(2 - \sigma_s)} > 0,$$

    and
    $h(\bar p) = \bar p$, $h(p_w^*) = p_s^*$;

3. social welfare along the path, $V(x) = CS_w(x) + \pi_w(x) + CS_s(h(x)) + \pi_s(h(x))$, is continuous on
    $[p_w^*, \bar p]$ and differentiable at every interior point, with

    $$V'(x) = q_w'(\bar p)\,(2 - \sigma_w)\,\delta(x), \qquad
    \delta(x) = \frac{x - c}{2 - \sigma_w}\,\frac{q_w'(x)}{q_w'(\bar p)} - \frac{h(x) - c}{2 - \sigma_s}\,\frac{q_s'(h(x))}{q_s'(\bar p)},$$

    and $q_w'(\bar p)(2 - \sigma_w) < 0$, so $V'(x)$ has the sign opposite to $\delta(x)$.

**The affine form.** $m_k(p) = q_k'(\bar p)\bigl(q_k(p)/q_k'(p) + p - c\bigr)$, so $m_k$ is differentiable with

$$m_k'(p) = q_k'(\bar p)\bigl(1 - q_k q_k''/(q_k')^2 + 1\bigr) = q_k'(\bar p)\,(2 - \sigma_k),$$

a constant; by the mean value
theorem $m_k$ is affine with that slope, and $m_k(\bar p) = \pi_k'(\bar p)$. At $p_k^*$, $\pi_k' = 0$, so $\sigma_k < 2$ by
the curvature page, and since $\sigma_k$ is constant this holds on $J$. **The segment.** By
[the uniform price lies between the discriminatory prices](uniform-price-between-discriminatory-prices.md),
$\pi_w'(\bar p) + \pi_s'(\bar p) = 0$ and $p_w^* < \bar p < p_s^*$. With the affine forms the condition reads

$$q_w'(\bar p)(2 - \sigma_w)(p_w - \bar p) + q_s'(\bar p)(2 - \sigma_s)(p_s - \bar p) = 0,$$

which is $p_s = h(p_w)$; both slopes
are negative, so $\kappa > 0$. Since $m_k(p_k^*) = 0$, the point $(p_w^*, h(p_w^*))$ satisfies $m_s(h(p_w^*)) = 0$, and the
affine $m_s$ with nonzero slope vanishes only at $p_s^*$; so $h$ maps $[p_w^*, \bar p]$ onto $[\bar p, p_s^*]$.
**Welfare.** $J$ is open and contains the closed segment, so $x \mapsto (x, h(x))$ maps some open interval containing
$[p_w^*, \bar p]$ into $J \times J$; by
[the marginal welfare effect of price changes](marginal-welfare-effect-of-price-changes.md) $V$ is differentiable there, with
$V'(x) = (x - c)q_w'(x) + (h(x) - c)\,q_s'(h(x))\,h'(x)$ and $h' = -\kappa$, which is the displayed formula after factoring
out $q_w'(\bar p)(2 - \sigma_w)$.

## Depends on

- [Monopoly third-degree discrimination in two markets](third-degree-discrimination-in-two-markets.md)
- [Curvature of inverse demand in third-degree discrimination](curvature-of-inverse-demand.md)

## Proof depends on

- [The uniform price lies between the discriminatory prices](uniform-price-between-discriminatory-prices.md)
- [Marginal welfare effect of price changes and its decomposition](marginal-welfare-effect-of-price-changes.md)
- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/rolle-s-theorem-and-the-mean-value-theorem/mean-value-theorem.md)

## Sources

- I. Aguirre, S. Cowan and J. Vickers, "Monopoly price discrimination and demand curvature", *American Economic Review* 100(4):1601–1615, 2010, <https://doi.org/10.1257/aer.100.4.1601>, Section IV: the quantity-restriction problem
    (maximize $\sum_i \Pi_i(q_i)$ subject to

    $$-p_w'(\bar q_w)(q_w - \bar q_w) \le -p_s'(\bar q_s)(q_s - \bar q_s) + t$$

    ), its
    first-order condition (8), $\Pi_w'(q_w(t))/p_w'(\bar q_w) + \Pi_s'(q_s(t))/p_s'(\bar q_s) = 0$, and equation (9), the
    function $\delta(t)$ whose sign is that of $W'(t)$. This page writes (8) in prices, using $\Pi_k'(q_k(p)) = \pi_k'(p)/q_k'(p)$
    and $1/p_k'(\bar q_k) = q_k'(\bar p)$, and with $p_k'(\bar q_k)/p_k'(q_k) = q_k'(p)/q_k'(\bar p)$ in (9); it states the
    result only under the constant curvature that Proposition 5 assumes, where the path of solutions is a segment in
    prices, and parametrizes it by the weak-market price instead of by $t$. The orientation is reversed: $t$ increases as
    the weak price falls, so $V'$ has the sign opposite to $\delta$.
    Checked against the authors' accepted manuscript (Oxford University Research Archive); proposition and equation
    numbering as there.
