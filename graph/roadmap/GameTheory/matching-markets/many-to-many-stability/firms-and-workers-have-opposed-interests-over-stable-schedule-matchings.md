# Firms and workers have opposed interests over stable schedule matchings

In a market of [stable schedule matchings](stable-schedule-matchings.md), for stable matchings $X$ and $Y$,

$$X \succeq_F Y \quad \text{if and only if} \quad Y \succeq_W X.$$

## Depends on

- [Stable schedule matchings](stable-schedule-matchings.md)

## Proof depends on

- [Stable schedule matchings absorb preferred acceptable matchings](stable-schedule-matchings-absorb-preferred-acceptable-matchings.md)

If $X \succeq_F Y$, apply the absorption result to the stable matching $Y$ and the $F$-acceptable matching $X$: $C_w(y(w) \vee x(w)) = y(w)$ for every worker, which is $y(w) \succeq_w x(w)$, so $Y \succeq_W X$. If $Y \succeq_W X$, the exchanged form of the absorption result, applied to the stable matching $X$ and the $W$-acceptable matching $Y$, gives $C_f(x(f) \vee y(f)) = x(f)$ for every firm, so $X \succeq_F Y$.

## Sources

- Ahmet Alkan and David Gale, "Stable schedule matching under revealed preference", Journal of Economic Theory 112 (2003), 289–306, Section 3.2, Corollary 2 (polarity); read in the published article posted in the first author's institutional repository. <https://doi.org/10.1016/S0022-0531(03)00096-6>
