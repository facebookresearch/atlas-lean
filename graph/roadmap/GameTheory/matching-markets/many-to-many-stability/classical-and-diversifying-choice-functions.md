# Classical and diversifying choice functions

In the setting of [schedule choice functions](schedule-choice-functions-and-revealed-preference.md), let the $n$ items share a unit, so that the *size* $|x| = \sum_i x(i)$ makes sense, and fix a *quota* $q > 0$. A choice function $C$ is *quota filling* if

$$|C(x)| = q \text{ when } |x| \ge q, \qquad C(x) = x \text{ when } |x| \le q.$$

Two quota-filling choice functions, each with $C(x) = x$ when $|x| \le q$:

- *Classical.* The items are ranked, item $1$ first. The domain is $\bar B$, or its integer points when $q$ is an integer. If $|x| > q$, let $j \ge 0$ be the index with $r = \sum_{i \le j} x(i) \le q < r + x(j+1)$, and put $C(x) = (x(1), \dots, x(j), q - r, 0, \dots, 0)$. The agent fills as much of the quota as it can with the best items.
- *Diversifying.* The domain is $\bar B$. If $|x| > q$, let $r > 0$ be the number with $\sum_i \min(r, x(i)) = q$, and put $C(x)(i) = \min(r, x(i))$ for every item. The agent uses all items as equally as it can.

The number $r$ exists and is unique: $r \mapsto \sum_i \min(r, x(i))$ is continuous, is $0$ at $r = 0$, exceeds $q$ at $r = \max_i x(i)$, and is strictly increasing below that point. With quota $5$ and $x = (2, 1, 0, 4, 2)$, the classical choice is $(2, 1, 0, 2, 0)$ and the diversifying choice is $(4/3, 1, 0, 4/3, 4/3)$.

## Depends on

- [Schedule choice functions and revealed preference](schedule-choice-functions-and-revealed-preference.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Ahmet Alkan and David Gale, "Stable schedule matching under revealed preference", Journal of Economic Theory 112 (2003), 289–306, Section 2, the size, quota and quota-filling definitions and Examples 1 and 2; read in the published article posted in the first author's institutional repository. <https://doi.org/10.1016/S0022-0531(03)00096-6>
