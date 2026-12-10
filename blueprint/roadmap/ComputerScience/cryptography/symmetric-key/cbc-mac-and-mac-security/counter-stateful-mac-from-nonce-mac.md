# Counter-stateful MACs from nonce-based MACs

Let a nonce-based MAC $(S, V)$, whose tagging and verification take the nonce as an extra input, have forgery probability at most $\varepsilon$ against every admissible adversary that makes at most $q$ signing queries and never repeats a nonce, for some class of admissible adversaries, where a forgery $(m, N, t)$ wins when $V(k, m, t, N)$ accepts and $(m, N)$ was never a signing query. The stateful MAC that keeps a counter $i$, starting at $0$, tags the $i$-th message $m$ as $(i, S(k, m, i))$ and increments $i$, and verifies $(i, t)$ by $V(k, m, t, i)$, then has forgery probability at most $\varepsilon$ against every adversary that makes at most $q$ signing queries and whose reduction to the nonce-based MAC, answering its signing queries at the successive counter values, is admissible, where a forgery $(m, (i, t))$ wins when $V(k, m, t, i)$ accepts and $m$ was never signed.

## Sources

- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023, Section 7.5 (nonce-based MACs, pp. 273–274).
