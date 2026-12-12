# Entry hurts the entrant's side and helps the other side in stable schedule matching

Let $M'$ be a market of [stable schedule matchings](stable-schedule-matchings.md) with firms $F$, workers $W$ and bound matrix $B'$.

*Firm entry.* For a firm $\phi \in F$, let $B$ be $B'$ with the row of $\phi$ replaced by $0$, and let $M$ be the market with bound matrix $B$. In $M$, each agent's choice function is the restriction of its choice function in $M'$ to the vectors bounded by its row or column of $B$. So in $M$ the firm $\phi$ has only the schedule $0$, and $M$ is the market without $\phi$.

*Worker entry.* For a worker $\omega \in W$, define $B$ and $M$ in the same way with the column of $\omega$ replaced by $0$.

A matching of $M$ is a matching of $M'$, and the restriction of a consistent, persistent and continuous choice function to such a smaller bound keeps these properties, since $C(x) \le x$. Let $\hat X$ and $\hat X'$ be the [firm-optimal stable matchings](offers-and-counteroffers-reach-the-firm-optimal-stable-schedule-matching.md) of $M$ and $M'$, and compare schedules in $M'$.

1. *Firm entry.* Every stable matching $X'$ of $M'$ satisfies $\hat x(f) \succeq_f x'(f)$ for every firm $f \ne \phi$, and $x'(w) \succeq_w \hat x(w)$ for every worker $w$. In particular this holds for $X' = \hat X'$: no incumbent firm gains and no worker loses.
2. *Worker entry.* $\hat x'(f) \succeq_f \hat x(f)$ for every firm $f$, and $\hat x(w) \succeq_w \hat x'(w)$ for every worker $w \ne \omega$: no firm loses and no incumbent worker gains.

## Depends on

- [Stable schedule matchings](stable-schedule-matchings.md)
- [Offers and counteroffers reach the firm-optimal stable schedule matching](offers-and-counteroffers-reach-the-firm-optimal-stable-schedule-matching.md)

## Proof depends on

- [Stable schedule matchings exist](stable-schedule-matchings-exist.md)
- [Stable schedule matchings absorb preferred acceptable matchings](stable-schedule-matchings-absorb-preferred-acceptable-matchings.md)
- [Satiation passes to revealed-preference joins and meets](satiation-passes-to-revealed-preference-joins-and-meets.md)

The proof below is derived here. It compares the stable matchings of the larger market with the offers and counteroffers of the smaller one, or the reverse, rather than continuing the algorithm after the entry.

*Two facts about one choice function $C$.*

- (a) If $x$ is acceptable and $x \le c$, then $C(c) \succeq x$. Indeed $C(c) \vee x$ lies between $C(c)$ and $c$, so consistency gives $C(C(c) \vee x) = C(c)$.
- (b) For the firm-optimal matching of a market with bound matrix $B$, put $B^0 = B$ and form the offers and counteroffers $X^k = C_F(B^k)$, $Y^k = C_W(X^k)$ and $B^{k+1}$ of [the existence statement](stable-schedule-matchings-exist.md). The $B^k$ decrease to $\hat B$, and $\hat X = C_F(\hat B)$ by continuity. If $b^{k+1}(fw) < b^k(fw)$, then the update rule gives $y^k(fw) < x^k(fw)$ and $b^{k+1}(fw) = y^k(fw)$.

*Firm entry: incumbent firms.* Let $(B^k, X^k, Y^k)$ be the sequences of $M$, and $X'$ a stable matching of $M'$. We show $x'(fw) \le b^k(fw)$ for every $k$, every firm $f \ne \phi$ and every worker $w$. For $k = 0$ this holds because these rows of $B$ and $B'$ agree. Suppose it holds for $k$, and that $b^{k+1}(fw) < x'(fw)$ for some $f \ne \phi$.

- By (b), $y^k(fw) < x^k(fw)$ and $y^k(fw) < x'(fw)$.
- Let $Z$ be the matching of $M'$ with rows $z(g) = x^k(g)$ for $g \ne \phi$ and $z(\phi) = x'(\phi)$. It is $F$-acceptable. For $g \ne \phi$, $x'(g) \le b^k(g)$ and (a) give $x^k(g) \succeq_g x'(g)$. So $Z \succeq_F X'$.
- Since $X'$ is stable in $M'$, absorption gives $C_w(x'(w) \vee z(w)) = x'(w)$.
- The column $x^k(w)$ is $z(w)$ with its $\phi$-entry lowered to $0$, so $x^k(w) \le x'(w) \vee z(w)$. Persistence gives

$$y^k(w) = C_w(x^k(w)) \ge x'(w) \wedge x^k(w),$$

so $y^k(fw) \ge \min(x'(fw), x^k(fw))$, a contradiction.

Hence $x'(f) \le \hat b(f)$ for $f \ne \phi$, and (a) gives $\hat x(f) = C_f(\hat b(f)) \succeq_f x'(f)$.

*Firm entry: workers.* Let $Z'$ be $\hat X$ with the row of $\phi$ replaced by $x'(\phi)$. It is $F$-acceptable, and $Z' \succeq_F X'$ by the previous step. Absorption gives $C_w(x'(w) \vee z'(w)) = x'(w)$. As $\hat x(w) \le z'(w)$, the vector $x'(w) \vee \hat x(w)$ lies between $x'(w)$ and $x'(w) \vee z'(w)$. Consistency gives $C_w(x'(w) \vee \hat x(w)) = x'(w)$, that is, $x'(w) \succeq_w \hat x(w)$.

*Worker entry: a lemma.* Let $V$ be an $F$-acceptable matching of $M'$ with $v(f) \succeq_f \hat x(f)$ for every firm. Then $C_w(\hat x(w) \vee v(w)) = \hat x(w)$ for every $w \ne \omega$.

- Suppose not, and let $z = C_w(\hat x(w) \vee v(w))$, for a worker $w \ne \omega$, whose bounds are the same in $M$ and $M'$.
- As $z \vee \hat x(w)$ lies between $z$ and $\hat x(w) \vee v(w)$, consistency gives $z \succeq_w \hat x(w)$. If $z \le \hat x(w)$, consistency would give $\hat x(w) = C_w(\hat x(w)) = z$. So $z(fw) > \hat x(fw)$ for some firm $f$.
- By item 1 of [satiation under joins and meets](satiation-passes-to-revealed-preference-joins-and-meets.md), $\hat x(w)$ is not $f$-satiated. Also $\hat x(fw) < z(fw) \le v(fw)$.
- Let $t$ be $v(f) \vee \hat x(f)$ with its $\omega$-entry set to $0$. It is a vector of $M$ with $t \ge \hat x(f)$, and $t \le v(f) \vee \hat x(f)$, where $C_f$ returns $v(f)$. Persistence gives $C_f(t) \ge v(f) \wedge t$, so the $w$-entry of $C_f(t)$ is at least $v(fw) > \hat x(fw)$.
- So $\hat x(f)$ is not $w$-satiated in $M$. Neither side of the pair $f, w$ is satiated, contradicting the stability of $\hat X$ in $M$.

*Worker entry: firms.* Let $(B'^k, X'^k, Y'^k)$ be the sequences of $M'$. We show $\hat X \le B'^k$ for every $k$. For $k = 0$, $\hat X \le B \le B'$. Suppose $\hat X \le B'^k$ and $b'^{k+1}(fw) < \hat x(fw)$.

- Then $w \ne \omega$, because $\hat x(f\omega) = 0$. By (b), $y'^k(fw) < x'^k(fw)$ and $y'^k(fw) < \hat x(fw)$.
- By (a), $x'^k(f) \succeq_f \hat x(f)$ for every firm, so the lemma applies to $V = X'^k$ and gives $C_w(\hat x(w) \vee x'^k(w)) = \hat x(w)$.
- Persistence gives $y'^k(w) \ge \hat x(w) \wedge x'^k(w)$, a contradiction at $f$.

Hence $\hat X \le \hat B'$, and (a) gives $\hat x'(f) = C_f(\hat b'(f)) \succeq_f \hat x(f)$ for every firm.

*Worker entry: workers.* The lemma applies to $V = \hat X'$ by the previous step. It gives $C_w(\hat x(w) \vee \hat x'(w)) = \hat x(w)$, that is, $\hat x(w) \succeq_w \hat x'(w)$, for every $w \ne \omega$.

## Sources

- Ahmet Alkan and David Gale, "Stable schedule matching under revealed preference", Journal of Economic Theory 112 (2003), 289–306, Section 3.2, Theorem 3 (comparative statics); read in the published article posted in the first author's institutional repository. <https://doi.org/10.1016/S0022-0531(03)00096-6>
