# Firm joins of stable schedule matchings equal worker meets

In a market of [stable schedule matchings](../../many-to-many-stability/stable-schedule-matchings.md), every choice function is consistent, persistent and continuous on $\bar B$ or its integer points, so its acceptable schedules have [joins and meets](../../many-to-many-stability/revealed-preference-on-schedules-has-meets.md). For matchings $X, X'$, let $X \curlyvee_F X'$ and $X \curlywedge_F X'$ be the matchings whose $f$-rows are $x(f) \curlyvee_f x'(f)$ and $x(f) \curlywedge_f x'(f)$, and define $X \curlyvee_W X'$ and $X \curlywedge_W X'$ through the $w$-columns. Let $X, X'$ be stable. Then:

1. $X \curlyvee_F X' \le X \curlywedge_W X'$ and $X \curlyvee_W X' \le X \curlywedge_F X'$, entrywise;
2. if every choice function is [size monotone](size-monotone-choice-functions.md), then $X \curlyvee_F X' = X \curlywedge_W X'$ and $X \curlyvee_W X' = X \curlywedge_F X'$, and every agent's schedules in these four matchings satisfy $|x^{\curlyvee}(a)| = |x^{\curlywedge}(a)|$, where $x^{\curlyvee}(a)$ and $x^{\curlywedge}(a)$ are its schedules in the join and the meet for its own side.

## Depends on

- [Stable schedule matchings](../../many-to-many-stability/stable-schedule-matchings.md)
- [Revealed preference on schedules has meets](../../many-to-many-stability/revealed-preference-on-schedules-has-meets.md)
- [Size-monotone choice functions](size-monotone-choice-functions.md)

## Proof depends on

- [Revealed-preference joins and meets of schedules bound each other](../../many-to-many-stability/revealed-preference-joins-and-meets-of-schedules-bound-each-other.md)
- [Satiation passes to revealed-preference joins and meets](../../many-to-many-stability/satiation-passes-to-revealed-preference-joins-and-meets.md)
- [Satiation of a schedule is read off its closure](../../many-to-many-stability/satiation-of-a-schedule-is-read-off-its-closure.md)

Write $X^F = X \curlyvee_F X'$, $X_W = X \curlywedge_W X'$, $X^W = X \curlyvee_W X'$ and $X_F = X \curlywedge_F X'$.

*Item 1.* Fix a pair $f, w$. Since $x^F(f) = C_f(x(f) \vee x'(f)) \le x(f) \vee x'(f)$, either $x^F(fw) \le \min(x(fw), x'(fw))$, or, say, $x(fw) < x^F(fw) \le x'(fw)$. In the first case, the bound $x(w) \curlywedge_w x'(w) \ge x(w) \wedge x'(w)$ gives $x^F(fw) \le x_W(fw)$. In the second case, $x^F(f) \succeq_f x(f)$ with a larger $w$-entry, so $x(f)$ is not $w$-satiated, and stability of $X$ makes $x(w)$ $f$-satiated. By the closure test, the closure $\bar x(w)$ has $f$-entry $b(fw)$, so

$$x^F(fw) \le x'(fw) = \bigl(\bar x(w) \wedge x'(w)\bigr)(f) \le \bigl(x(w) \curlywedge_w x'(w)\bigr)(f) = x_W(fw),$$

using the bound $x \curlywedge y \ge \bar x \wedge y$. The second inequality of item 1 is the first with firms and workers exchanged.

*Item 2.* Under size monotonicity, $x \succeq y$ implies $|x| \ge |y|$: the vector $x \vee y \ge y$ has $C(x \vee y) = x$, so $|x| = |C(x \vee y)| \ge |C(y)| = |y|$. For every worker, $x^W(w) \succeq_w x_W(w)$, so $|X_W| \le |X^W|$, where $|X|$ is the sum of all entries; likewise $|X_F| \le |X^F|$. Item 1 gives $|X^F| \le |X_W|$ and $|X^W| \le |X_F|$. Hence

$$|X^F| \le |X_W| \le |X^W| \le |X_F| \le |X^F|,$$

so all four sizes are equal. A nonnegative matrix that is entrywise at most another one of the same total is equal to it, so item 1 becomes $X^F = X_W$ and $X^W = X_F$. Finally, $|x_W(w)| \le |x^W(w)|$ for each worker, with equal totals, gives $|x^W(w)| = |x_W(w)|$ for every worker, and likewise for every firm.

## Sources

- Ahmet Alkan and David Gale, "Stable schedule matching under revealed preference", Journal of Economic Theory 112 (2003), 289–306, Section 3.3, Lemma 11, the remark on size monotonicity and Theorem 4 (lattice polarity) with their proofs; read in the published article posted in the first author's institutional repository. <https://doi.org/10.1016/S0022-0531(03)00096-6>
