# Stable schedule matchings absorb preferred acceptable matchings

In a market of [stable schedule matchings](stable-schedule-matchings.md), let $X$ be a stable matching and $Y$ an $F$-acceptable matching with $Y \succeq_F X$. Then

$$C_W(X \vee Y) = X,$$

that is, $C_w(x(w) \vee y(w)) = x(w)$ for every worker $w$. With firms and workers exchanged: if $Y$ is $W$-acceptable and $Y \succeq_W X$, then $C_F(X \vee Y) = X$.

## Depends on

- [Stable schedule matchings](stable-schedule-matchings.md)

## Proof depends on

- [Satiation passes to revealed-preference joins and meets](satiation-passes-to-revealed-preference-joins-and-meets.md)
- [Persistent schedule choice functions are subadditive and stationary](persistent-schedule-choice-functions-are-subadditive-and-stationary.md)

Suppose $z(w) = C_w(x(w) \vee y(w)) \ne x(w)$ for some worker $w$. By stationarity, $C_w(z(w) \vee x(w)) = C_w(x(w) \vee y(w) \vee x(w)) = z(w)$, so $z(w) \succeq_w x(w)$. If $z(w) \le x(w)$, then $z(w) \le x(w) \le x(w) \vee y(w)$ and consistency would give $x(w) = C_w(x(w)) = z(w)$. So $z(fw) > x(fw)$ for some firm $f$.

By item 1 of the satiation page applied to $w$, $x(w)$ is not $f$-satiated. Also $x(fw) < z(fw) \le \max(x(fw), y(fw))$, so $y(fw) > x(fw)$. Since $y(f) \succeq_f x(f)$, the same item applied to $f$ shows that $x(f)$ is not $w$-satiated. So the pair $f, w$ has no satiated side, contradicting stability of $X$. The exchanged statement has the same proof with the roles of firms and workers swapped.

## Sources

- Ahmet Alkan and David Gale, "Stable schedule matching under revealed preference", Journal of Economic Theory 112 (2003), 289–306, Section 3.2, Lemma 10 and its proof; read in the published article posted in the first author's institutional repository. <https://doi.org/10.1016/S0022-0531(03)00096-6>
