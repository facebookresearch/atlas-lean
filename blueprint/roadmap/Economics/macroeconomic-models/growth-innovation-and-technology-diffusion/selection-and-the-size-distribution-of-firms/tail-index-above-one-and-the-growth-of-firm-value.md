# Tail index above one and the growth of firm value

Let $\mu \in \mathbb R$, $\sigma > 0$, $\delta > 0$ and $\eta \ge 0$, and let $\zeta$ be the tail index of the [stationary size distribution with imitation](stationary-size-distribution-with-imitation.md),

$$\zeta = -\Bigl(\frac{\mu}{\sigma^2} + \frac1\delta\Bigr) + \sqrt{\Bigl(\frac{\mu}{\sigma^2}\Bigr)^2 + \frac{1}{\delta^2} + \frac{\eta}{\sigma^2/2}} .$$

**Lemma A1.** Let $r$ and $\kappa$ be real numbers with $r > \kappa + \eta$. If $\zeta > 1$, then $r - \kappa > \mu + \tfrac12\sigma^2$.

*Proof.* If $\mu + \tfrac12\sigma^2 \le \eta$, then $r - \kappa > \eta \ge \mu + \tfrac12\sigma^2$. Suppose instead that $\mu + \tfrac12\sigma^2 > \eta$; we show $\zeta < 1$, so this case cannot occur.

- *A quadratic.* $\zeta$ is the larger root of

    $$Q(z) = \tfrac12\sigma^2z^2 + \Bigl(\mu + \frac{\sigma^2}{\delta}\Bigr)z + \frac\mu\delta - \eta,$$

    whose vertex is at $-\mu/\sigma^2 - 1/\delta$.

- *Signs.* $Q(1) = (\mu + \tfrac12\sigma^2 - \eta) + (\mu + \sigma^2)/\delta$. Here $\mu > \eta - \tfrac12\sigma^2 \ge -\tfrac12\sigma^2$, so $\mu + \sigma^2 > 0$ and $Q(1) > 0$, and the vertex lies below
    $\tfrac12 - 1/\delta < 1$.

- *Conclusion.* A quadratic with positive leading coefficient that is positive at a point to the right of its vertex has both roots below that
    point, so $\zeta < 1$. $\square$

The source states Lemma A1 in its Appendix I, within the existence part of the proof of its Proposition 2, where $r$ is the interest rate and $\kappa$
the growth rate of consumption, without a separate proof; the proof here is this page's own. Its Lemma A2 and Proposition 2 are not stated here.

## Depends on

- [Stationary size distribution with imitation](stationary-size-distribution-with-imitation.md)

## Proof depends on

None.

## Sources

- E. G. J. Luttmer, "Selection, growth, and the size distribution of firms", *Quarterly Journal of Economics* 122(3):1103–1144, 2007, <https://doi.org/10.1162/qjec.122.3.1103>, equation (24) (printed p.1125) and Appendix I, Lemma A1 (printed p.1139).
