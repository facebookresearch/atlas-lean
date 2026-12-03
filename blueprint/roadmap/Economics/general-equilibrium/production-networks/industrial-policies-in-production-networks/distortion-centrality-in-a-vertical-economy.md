# Distortion centrality in a vertical economy

Consider a [distorted equilibrium](distorted-equilibrium.md) with $S = 3$ sectors in a vertical chain:

- sector $1$ produces from labor alone;
- sector $2$ uses good $1$ and labor, and sector $3$ uses good $2$ and labor;
- good $1$ is used only by sector $2$, good $2$ only by sector $3$, and good $3$ only in final production.

So $\hat\omega_{21} = \hat\omega_{32} = 1$, $\hat\omega^F_3 = 1$, and all other entries of $\hat\Omega$ and $\hat\omega^F$ vanish. Assume every $Q_i > 0$ and write $\chi_2 = \chi_{21}$ and $\chi_3 = \chi_{32}$.

**Theorem.** With $\delta = WL/Y$,

$$(\xi_1, \xi_2, \xi_3) = \delta\,\bigl((1 + \chi_3)(1 + \chi_2),\ 1 + \chi_3,\ 1\bigr).$$

In particular $\xi_1 \ge \xi_2 \ge \xi_3$, whatever the distortions.

**Proof.** By [distortion centrality accumulates upstream](distortion-centrality-accumulates-upstream.md):

- $\xi_3 = \hat\omega^F_3\delta = \delta$;
- $\xi_2 = \xi_3(1 + \chi_{32})\hat\omega_{32} = \delta(1 + \chi_3)$;
- for sector $1$,

    $$\xi_1 = \xi_2(1 + \chi_{21})\hat\omega_{21} = \delta(1 + \chi_3)(1 + \chi_2).$$

The ordering follows because $\chi_2, \chi_3 \ge 0$. ∎

## Depends on

- [Distorted equilibrium](distorted-equilibrium.md)

## Proof depends on

- [Distortion centrality accumulates upstream](distortion-centrality-accumulates-upstream.md)

## Sources

- E. Liu, "Industrial policies in production networks", *The Quarterly Journal of Economics* 134(4):1883–1948, 2019, <https://doi.org/10.1093/qje/qjz024>: Section 5, the vertical production network example and Figure I. Locators are to the working paper draft of October 2017, whose text was read; the published numbering was not checked. Pages 27–29.
