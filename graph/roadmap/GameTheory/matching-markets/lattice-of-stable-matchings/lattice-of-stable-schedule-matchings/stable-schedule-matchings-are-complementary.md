# Stable schedule matchings are complementary

In a market of [stable schedule matchings](../../many-to-many-stability/stable-schedule-matchings.md) whose choice functions are all [size monotone](size-monotone-choice-functions.md), any stable matchings $X, X'$ satisfy

$$(X \curlyvee_F X') \vee (X \curlywedge_F X') = X \vee X' \qquad \text{and} \qquad (X \curlyvee_F X') \wedge (X \curlywedge_F X') = X \wedge X',$$

with the notation of [firm joins of stable schedule matchings equal worker meets](firm-joins-of-stable-schedule-matchings-equal-worker-meets.md). Equivalently, for every pair $f, w$, the two entries of the join and the meet at $fw$ are the two entries $x(fw), x'(fw)$, in some order.

## Depends on

- [Firm joins of stable schedule matchings equal worker meets](firm-joins-of-stable-schedule-matchings-equal-worker-meets.md)

## Proof depends on

- [Revealed-preference joins and meets of schedules bound each other](../../many-to-many-stability/revealed-preference-joins-and-meets-of-schedules-bound-each-other.md)
- [Every agent has schedules of one size across stable schedule matchings](every-agent-has-schedules-of-one-size-across-stable-schedule-matchings.md)

Write $X^F = X \curlyvee_F X'$ and $X_F = X \curlywedge_F X'$, and fix a firm $f$.

*Meets.* The bound on joins and meets gives

$$x^F(f) \wedge x_F(f) \le x(f) \wedge x'(f). \tag{1}$$

*Joins.* $X_F = X \curlyvee_W X'$, so $x_F(fw) = (x(w) \curlyvee_w x'(w))(f) \le x(fw) \vee x'(fw)$, as a choice never exceeds its input; and $x^F(f) = C_f(x(f) \vee x'(f)) \le x(f) \vee x'(f)$. Hence

$$x^F(f) \vee x_F(f) \le x(f) \vee x'(f). \tag{2}$$

*Sizes.* For vectors, $|u \vee v| + |u \wedge v| = |u| + |v|$. All four schedules $x^F(f), x_F(f), x(f), x'(f)$ have the same size, because $X^F$ and $X_F$ are stable. So (2) gives $|x^F(f) \wedge x_F(f)| \ge |x(f) \wedge x'(f)|$. With (1), the two sides of (1) are entrywise ordered with equal totals, hence equal; then the two sides of (2) have equal totals too, hence are equal. Doing this for every firm gives both identities.

*Pairs.* At each entry, (1) and (2) as equalities say that the minimum and maximum of $x^F(fw), x_F(fw)$ are those of $x(fw), x'(fw)$.

## Sources

- Ahmet Alkan and David Gale, "Stable schedule matching under revealed preference", Journal of Economic Theory 112 (2003), 289–306, Section 3.4, Theorem 7 (complementarity) and its proof; read in the published article posted in the first author's institutional repository. <https://doi.org/10.1016/S0022-0531(03)00096-6>
