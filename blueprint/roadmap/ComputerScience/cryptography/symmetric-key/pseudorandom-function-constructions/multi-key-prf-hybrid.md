# Several independent keys of a pseudorandom function

Fix the unit-cost random-access machine of the linked declaration's module. Programs get $n$, $b$, $k$ and the number of oracles in registers 0–3. Each instruction, each random bit read from a presampled tape and each oracle query costs one step. An evaluator call costs its executed steps plus $1 + b + 2k$. Let $F$ map $k$-bit keys and $b$-bit inputs to $k$-bit outputs (the setting of the cascade), computed in at most $T$ steps, on every key and input, by an oracle-free program that reads no random bits. There is a positive integer $c$ with the following property. Take any $Q, q, t, r$ and any program $D$ with $Q$ oracles that, on every oracle and coin tape, halts within $t$ steps after reading at most $r$ random bits, and that makes at most $q$ queries in total along every path. Let the budget be $t' = t + c\,(Qk + qT + q(k + b)\lceil \log_2 \max(2, q) \rceil)$.

1. There is a single-oracle program that halts within $t'$ steps on every oracle and coin tape and makes at most $q$ queries, whose PRF advantage against $F$, times $Q$, is at least the advantage of $D$ in distinguishing $F(k_1, \cdot), \dots, F(k_Q, \cdot)$, for independent uniform keys, from $Q$ independent uniformly random functions.
2. Hence that advantage is at most $Q \cdot \varepsilon$, where $\varepsilon$ is the supremum of the PRF advantages against $F$ of single-oracle programs within these budgets.
3. Let $Q(n)$ be polynomially bounded and computable in polynomial time, let $b(n)$ and $k(n)$ be polynomially bounded, and let one oracle-free program compute $F_n$ in time polynomial in $n$. If $F$ is PRF-secure against uniform polynomial-time single-oracle programs with polynomially many random bits, then $Q(n)$ independent keys of $F$ are jointly pseudorandom against uniform polynomial-time programs with $Q(n)$ oracles and polynomially many random bits.

## Expansion

Statement prerequisites:

- [Asymptotic PRF security relative to a class of distinguishers](../pseudorandom-functions/prfsecure.md)

Proof prerequisites:

- [Hybrid argument](../../security-games/games-and-advantages/advantage-le-sum.md)

## Sources

- M. Bellare, R. Canetti and H. Krawczyk, "Pseudorandom Functions Revisited: The Cascade Construction and its Concrete Security", Proceedings of the 37th Annual Symposium on Foundations of Computer Science (FOCS 1996), IEEE, 1996, pp. 514–523; Lemma 3.3 of the full version (the $m$-oracle family $mF$, $m$ independent instances of $F$ against $m$ independent random functions, has $\varepsilon = m\varepsilon'$ with the running-time loss above; the proof is this hybrid).
