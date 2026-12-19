# Uniqueness and discipline of interior exit equilibria under action monitoring

In the [model of exit by an informed large shareholder](exit-threat-model.md) with action-only monitoring and liquidity-shock probability $\theta \in (0, 1)$, write $F(x) = \Pr(\tilde\delta < x)$ and $\mathbb{E}(\tilde\delta; A)$ for the expectation of $\tilde\delta$ on an event $A$, and let

$$
E^B_s(x) = \frac{\mathbb{E}(\tilde\delta;\ \tilde\delta \le x)}{\theta + (1 - \theta) F(x)}, \qquad E^G_s(x) = \frac{\theta\,\mathbb{E}(\tilde\delta;\ \tilde\delta \ge x)}{\theta + (1 - \theta) F(x)}, \qquad E^G_{ns}(x) = \mathbb{E}(\tilde\delta \mid \tilde\delta \ge x).
$$

1. **Model B.** In every equilibrium in which the manager takes the action exactly when $\tilde\delta \le x$, with $x < \bar\delta$: the large shareholder sells if the action is taken; the market's expectations of $\tilde a\tilde\delta$ after a sale and after no sale are $E^B_s(x)$ and $0$;

    $$
    \beta - (1 - \theta)\,\omega_1\,E^B_s(x) - \omega_2 x = 0;
    $$

    $x < \beta/\omega_2$; and the equilibrium is disciplining. This equation has at most one real solution.
2. **Model G.** In every equilibrium in which the manager takes the action exactly when $\tilde\delta \ge x$, with $x < \bar\delta$: the large shareholder sells if the action is not taken; the market's expectations of $\tilde a\tilde\delta$ after a sale and after no sale are $E^G_s(x)$ and $E^G_{ns}(x)$;

    $$
    -\beta + (1 - \theta)\,\omega_1\bigl(E^G_{ns}(x) - E^G_s(x)\bigr) + \omega_2 x = 0;
    $$

    and $x < \beta/\omega_2$. This equation has at most one solution below $\bar\delta$.
3. If $x_B$ solves the equation of Model B and $x_G < \bar\delta$ solves that of Model G, then $x_G < x_B$.

Existence of an interior cutoff is not part of this statement.

## Sources

- A. R. Admati and P. Pfleiderer, "The “Wall Street Walk” and Shareholder Activism: Exit as a Form of Voice", *Review of Financial Studies* 22(7):2645–2685, 2009, [doi:10.1093/rfs/hhp037](https://doi.org/10.1093/rfs/hhp037), Section 2, equations (4), (5), (9), (10) and Proposition 1 (i), (ii), (iv) with its proof in the appendix, which state the uniqueness for equilibria and the comparison for equilibrium cutoffs; locators refer to the Stanford research paper version of July 2007 marked as forthcoming in the journal.
