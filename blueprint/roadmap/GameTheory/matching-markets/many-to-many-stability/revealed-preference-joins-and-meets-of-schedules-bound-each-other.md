# Revealed-preference joins and meets of schedules bound each other

For acceptable schedules $x, y$ of a choice function as in [revealed preference on schedules has meets](revealed-preference-on-schedules-has-meets.md), with join $x \curlyvee y$ and meet $x \curlywedge y$:

1. $x \curlywedge y \ge x \wedge \bar y$ and $x \curlywedge y \ge \bar x \wedge y$, so in particular $x \curlywedge y \ge x \wedge y$;
2. $(x \curlywedge y) \wedge (x \curlyvee y) \le x \wedge y$.

The inequalities are componentwise.

## Depends on

- [Revealed preference on schedules has meets](revealed-preference-on-schedules-has-meets.md)

## Proof depends on

- [Satiation of a schedule is read off its closure](satiation-of-a-schedule-is-read-off-its-closure.md)
- [Persistent schedule choice functions are subadditive and stationary](persistent-schedule-choice-functions-are-subadditive-and-stationary.md)

*Item 1.* Since $\bar x \ge \bar x \wedge \bar y$, persistence gives

$$x \curlywedge y = C(\bar x \wedge \bar y) \ge C(\bar x) \wedge \bar x \wedge \bar y = x \wedge \bar x \wedge \bar y = x \wedge \bar y,$$

using $C(\bar x) = x \le \bar x$. Exchanging $x$ and $y$ gives the second inequality, and $\bar y \ge y$ gives the third.

*Item 2.* Stationarity and $C(\bar x) = x$, $C(\bar y) = y$ give

$$C(\bar x \vee \bar y) = C(x \vee \bar y) = C(x \vee y) = x \curlyvee y.$$

Since $\bar x \vee \bar y \ge \bar x$, persistence gives $x = C(\bar x) \ge (x \curlyvee y) \wedge \bar x$, and likewise $y \ge (x \curlyvee y) \wedge \bar y$. Hence

$$x \wedge y \ge (x \curlyvee y) \wedge \bar x \wedge \bar y \ge (x \curlyvee y) \wedge C(\bar x \wedge \bar y) = (x \curlyvee y) \wedge (x \curlywedge y).$$

## Sources

- Ahmet Alkan and David Gale, "Stable schedule matching under revealed preference", Journal of Economic Theory 112 (2003), 289–306, Section 2.1, Lemmas 4 and 5 and their proofs; read in the published article posted in the first author's institutional repository. <https://doi.org/10.1016/S0022-0531(03)00096-6>
