# Pseudorandom coins derived from a pseudorandom function

For each security parameter $n$,
let $F_n$ have $N(n)$-bit keys, inputs and outputs, and let $\ell(n) \le N(n)$. Let `pad` inject
request words of length strictly less than $N(n)$ into $N(n)$ bits (different padded words
cannot be proper prefixes because they all have the same length). In the real game, a uniform
key $k$ and uniform experiment coins $s$ from a finite nonempty set $S_n$ are drawn independently.
Each request $w$ is answered statelessly by the first $\ell(n)$ bits of $F_n(k, \mathrm{pad}(w))$.
In the ideal game, the experiment uses the same uniform coin law, and a lazy random function
from the empty table supplies an independent uniform $\ell(n)$-bit answer on each fresh request
and reuses the recorded answer on every repeat. This includes $\ell(n)=0$ (the unique empty
answer) and $N(n)=0$ (no requests).

For every adaptive Boolean-output experiment and each $n$, the absolute difference of its
acceptance probabilities in the two games equals the PRF advantage of its simulation: use the
same experiment coins, send one padded query per request, and truncate the returned answer
before invoking the experiment's continuation. If $F$ is PRF-secure against `Admissible`, then
every experiment family whose simulation is in `Admissible` has negligible advantage. No
running-time model is imposed; the caller supplies the admissibility of the padded simulation.

This is the adaptive padded variant of the PRF replacement argument in Dan Boneh and Victor Shoup,
*A Graduate Course in Applied Cryptography*, version 0.6, Sections 4.4.1–4.4.2 and 4.4.4
(Theorem 4.8 is the fixed-query analogue). See also Oded Goldreich, *Two Remarks Concerning the
Goldwasser-Micali-Rivest Signature Scheme*, Section 3, p. 107, for the stateless application.
