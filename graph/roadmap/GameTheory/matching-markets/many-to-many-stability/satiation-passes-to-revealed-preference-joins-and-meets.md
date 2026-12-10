# Satiation passes to revealed-preference joins and meets

For acceptable schedules $x, y$ of a choice function as in [revealed preference on schedules has meets](revealed-preference-on-schedules-has-meets.md), and an item $i$, with [satiation](closure-and-satiation-of-schedules.md) as defined there:

1. if $x \succeq y$ and $x(i) > y(i)$, then $y$ is not $i$-satiated;
2. if $x$ or $y$ is $i$-satiated, then $x \curlyvee y$ is $i$-satiated;
3. if $x$ and $y$ are both $i$-satiated, then $x \curlywedge y$ is $i$-satiated.

## Depends on

- [Revealed preference on schedules has meets](revealed-preference-on-schedules-has-meets.md)

## Proof depends on

- [Satiation of a schedule is read off its closure](satiation-of-a-schedule-is-read-off-its-closure.md)
- [Persistent schedule choice functions are subadditive and stationary](persistent-schedule-choice-functions-are-subadditive-and-stationary.md)

*Item 1.* The vector $x \vee y$ lies in the domain and is at least $y$, and $C(x \vee y) = x$ because $x \succeq y$. So $C_i(x \vee y) = x(i) > y(i)$, and $y$ is not $i$-satiated.

*Item 2.* Say $x$ is $i$-satiated. Since $x \curlyvee y \succeq x$, item 4 of [satiation of a schedule is read off its closure](satiation-of-a-schedule-is-read-off-its-closure.md) shows that $x \curlyvee y$ is $i$-satiated.

*Item 3.* Let $b_i$ be the vector with $i$-th entry $b(i)$ and all others $0$. By item 3 of that page, $\bar x(i) = \bar y(i) = b(i)$, so $\bar x \vee b_i = \bar x$ and $\bar y \vee b_i = \bar y$. Stationarity and distributivity of $\vee$ over $\wedge$ give

$$C\bigl((x \curlywedge y) \vee b_i\bigr) = C\bigl((\bar x \wedge \bar y) \vee b_i\bigr) = C\bigl((\bar x \vee b_i) \wedge (\bar y \vee b_i)\bigr) = C(\bar x \wedge \bar y) = x \curlywedge y.$$

So $(x \curlywedge y) \vee b_i$ is at most the closure of $x \curlywedge y$, whose $i$-th entry is therefore $b(i)$, and item 3 again shows that $x \curlywedge y$ is $i$-satiated.

## Sources

- Ahmet Alkan and David Gale, "Stable schedule matching under revealed preference", Journal of Economic Theory 112 (2003), 289–306, Section 2.2, Lemma 8(ii) and Lemma 9 with their proofs; read in the published article posted in the first author's institutional repository. <https://doi.org/10.1016/S0022-0531(03)00096-6>
