# Satiation of a schedule is read off its closure

In the setting of [closure and satiation of schedules](closure-and-satiation-of-schedules.md), for acceptable schedules $x, y$ and an item $i$:

1. $C(\bar x) = x$;
2. if some $y \in B$ with $y \ge x$, $y(i) > x(i)$ and $C(y) = x$ exists, then $x$ is $i$-satiated;
3. $x$ is $i$-satiated if and only if $\bar x(i) = b(i)$;
4. if $x \succeq y$ in [revealed preference](schedule-choice-functions-and-revealed-preference.md) and $y$ is $i$-satiated, then $x$ is $i$-satiated.

The source asserts item 1 as a consequence of continuity; the proof below supplies the argument.

## Depends on

- [Closure and satiation of schedules](closure-and-satiation-of-schedules.md)

## Proof depends on

- [Persistent schedule choice functions are subadditive and stationary](persistent-schedule-choice-functions-are-subadditive-and-stationary.md)

*Item 1.* Let $S = \{y \in B : C(y) = x\}$, which contains $x$ because acceptable schedules are fixed points of a consistent $C$. If $y, y' \in S$, stationarity gives

$$C(y \vee y') = C(C(y) \vee y') = C(x \vee y') = C(C(y') \vee x) = C(x \vee x) = x,$$

so $S$ is closed under $\vee$. Hence $\bar x$ is the limit of a nondecreasing sequence $y_1 \le y_1 \vee y_2 \le \cdots$ in $S$ (finitely many joins suffice on the integer points). Each domain is closed, so $\bar x \in B$, and continuity gives $C(\bar x) = \lim C(y_1 \vee \cdots \vee y_k) = x$.

*Item 2.* Let $z \in B$ with $z \ge x$. If $z(i) \le x(i)$ then $C_i(z) \le z(i) \le x(i)$. Otherwise put $y' = z \wedge y \in B$. Then $y'(i) > x(i)$, and $C(y) = x \le y' \le y$, so consistency gives $C(y') = x$. As $z \ge y'$, persistence gives $x = C(y') \ge C(z) \wedge y'$; at item $i$, since $y'(i) > x(i)$, this forces $C_i(z) \le x(i)$.

*Item 3.* If $x(i) = b(i)$ both conditions hold, since $C_i(z) \le z(i) \le b(i)$. Let $x(i) < b(i)$. If $\bar x(i) = b(i)$, then $\bar x \ge x$, $\bar x(i) > x(i)$ and $C(\bar x) = x$ by item 1, so $x$ is $i$-satiated by item 2. Conversely, if $x$ is $i$-satiated, let $y = x \vee b_i \in B$. Satiation gives $C_i(y) \le x(i)$, and $C_j(y) \le y(j) = x(j)$ for $j \ne i$, so $C(y) \le x \le y$, and consistency gives $C(y) = C(x) = x$. Hence $y \le \bar x$ and $\bar x(i) \ge b(i)$; also $\bar x \le b$.

*Item 4.* By stationarity and $x \succeq y$,

$$C(\bar x \vee \bar y) = C(C(\bar x) \vee \bar y) = C(x \vee \bar y) = C(C(\bar y) \vee x) = C(x \vee y) = x,$$

using item 1 twice. So $\bar x \vee \bar y \le \bar x$, hence $\bar x(i) \ge \bar y(i) = b(i)$ by item 3 for $y$, and $x$ is $i$-satiated by item 3.

## Sources

- Ahmet Alkan and David Gale, "Stable schedule matching under revealed preference", Journal of Economic Theory 112 (2003), 289–306, Sections 2.1–2.2, the remark on continuity and Lemmas 6, 7 and 8(i) with their proofs; read in the published article posted in the first author's institutional repository. <https://doi.org/10.1016/S0022-0531(03)00096-6>
