# Revealed preference on schedules has meets

In the setting of [closure and satiation of schedules](closure-and-satiation-of-schedules.md), let $C$ be consistent, persistent and continuous on $\bar B$ or on its integer points. Then any two acceptable schedules $x, y$ have a greatest lower bound in [revealed preference](revealed-preference-on-schedules-is-a-partial-order-with-joins.md), namely

$$x \curlywedge y = C(\bar x \wedge \bar y).$$

So the acceptable schedules form a lattice under $\succeq$, with join $x \curlyvee y = C(x \vee y)$ and this meet. The meet can contain items in neither schedule: with the classical choice function of quota $2$ on four students ranked $1, 2, 3, 4$, $x = \{1, 3\}$ and $y = \{2, 3\}$ have $\bar x = \{1, 3, 4\}$, $\bar y = \{2, 3, 4\}$ and $x \curlywedge y = \{3, 4\}$.

## Depends on

- [Closure and satiation of schedules](closure-and-satiation-of-schedules.md)
- [Revealed preference on schedules is a partial order with joins](revealed-preference-on-schedules-is-a-partial-order-with-joins.md)

## Proof depends on

- [Satiation of a schedule is read off its closure](satiation-of-a-schedule-is-read-off-its-closure.md)
- [Persistent schedule choice functions are subadditive and stationary](persistent-schedule-choice-functions-are-subadditive-and-stationary.md)

The closures $\bar x, \bar y$ lie in the domain and satisfy $C(\bar x) = x$, $C(\bar y) = y$, and $x \le \bar x$, $y \le \bar y$. So $\bar x \wedge \bar y$ lies in the domain and $m = C(\bar x \wedge \bar y)$ is acceptable.

*$m$ is a lower bound.* By stationarity, $C(m \vee x) = C((\bar x \wedge \bar y) \vee x)$. Since $x \le (\bar x \wedge \bar y) \vee x \le \bar x$ and $C(\bar x) = x$, consistency gives $C((\bar x \wedge \bar y) \vee x) = x$. So $x \succeq m$, and likewise $y \succeq m$.

*$m$ is the greatest lower bound.* Let $z$ be acceptable with $x \succeq z$ and $y \succeq z$. Then $C(x \vee z) = x$, so $x \vee z \le \bar x$ by the definition of the closure, hence $z \le \bar x$; likewise $z \le \bar y$. So $(\bar x \wedge \bar y) \vee z = \bar x \wedge \bar y$, and stationarity gives $C(m \vee z) = C((\bar x \wedge \bar y) \vee z) = m$, that is $m \succeq z$.

## Sources

- Ahmet Alkan and David Gale, "Stable schedule matching under revealed preference", Journal of Economic Theory 112 (2003), 289–306, Section 2.1, Lemma 3 and its proof, and the college-admissions example after it; read in the published article posted in the first author's institutional repository. <https://doi.org/10.1016/S0022-0531(03)00096-6>
