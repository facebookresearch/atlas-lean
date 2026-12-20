# Classical agents keep their better items under revealed preference

Let $C$ be the [classical choice function](../../many-to-many-stability/classical-and-diversifying-choice-functions.md) with quota $q$, items ranked $1, 2, \dots, n$ with item $1$ best, and let $x, y$ be acceptable schedules with $x \succ y$ in [revealed preference](../../many-to-many-stability/schedule-choice-functions-and-revealed-preference.md). If $x(i) > 0$, then $x(j) \ge y(j)$ for every item $j < i$.

The proof below is derived here from the formula for the classical choice.

## Depends on

- [Classical and diversifying choice functions](../../many-to-many-stability/classical-and-diversifying-choice-functions.md)
- [Schedule choice functions and revealed preference](../../many-to-many-stability/schedule-choice-functions-and-revealed-preference.md)

## Proof depends on

None beyond the statement prerequisites.

Let $z = x \vee y$, so $C(z) = x$. If $|z| \le q$, then $x = C(z) = z \ge y$ and there is nothing to prove. Otherwise let $k$ be the index of the classical formula for $z$, with

$$x = C(z) = (z(1), \dots, z(k), q - r, 0, \dots, 0), \qquad r = \sum_{l \le k} z(l).$$

Every positive entry of $x$ has index at most $k + 1$, so $x(i) > 0$ gives $i \le k + 1$, and every $j < i$ has $j \le k$. For such $j$, $x(j) = z(j) = \max(x(j), y(j)) \ge y(j)$.

## Sources

- Ahmet Alkan and David Gale, "Stable schedule matching under revealed preference", Journal of Economic Theory 112 (2003), 289–306, Section 3.4, Corollary 4; read in the published article posted in the first author's institutional repository. <https://doi.org/10.1016/S0022-0531(03)00096-6>
