# Second-preimage resistance

Let $\mathrm{out} : \mathbb{N} \to \mathbb{N}$, and let $H$ be an unkeyed hash family: for each security parameter $n$, a function $H_n$ from $n$-bit strings to $\mathrm{out}(n)$-bit strings. Bit strings are encoded as lists of bits in increasing index order, and the parameter is given in unary as $1^n$, the list of $n$ ones. The family $H$ is **second-preimage resistant** when both of the following hold.

1. $H$ has a single evaluator that is [polynomial-time computable](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/is-poly-time.md): a function on pairs of bit lists that maps $(1^n, m)$ to $H_n(m)$ for every $n$ and every $n$-bit string $m$.
2. For every polynomial $q$ with natural-number coefficients, every family of finders of the following form has negligible success probability. At parameter $n$ the finder receives $1^n$, a uniform target $m \in \{0,1\}^n$ and an independent uniform tape $r \in \{0,1\}^{q(n)}$, and outputs an $n$-bit string $m'$ whose encoding is $\mathrm{run}(1^n, m, r)$, for one polynomial-time computable function $\mathrm{run}$ on triples of bit lists that serves every $n$. It succeeds when $m' \ne m$ and $H_n(m') = H_n(m)$. Negligible means a [negligible advantage](../../security-games/asymptotic-security/negligible-adv.md): the success probability at $n$ is at most $e(n)$ for all $n$, for some rational-valued $e$ with $e(n) \le 1/n^c$ for all large enough $n$, for every natural number $c$.

The second condition is [collision resistance](../../security-games/collision-resistant-and-target-collision-resista/collision-resistant.md) of the family $n \mapsto H_n$ with a one-point key set, with coins $\{0,1\}^n \times \{0,1\}^{q(n)}$, against the class of [collision finders](../../security-games/collision-resistant-and-target-collision-resista/collision-finder.md) whose coins are uniform on that set, whose first output is the target (the first coin component) and whose second output is computed by one such $\mathrm{run}$. There is no key, no commitment to a target and no compression assumption on $H$. At $n = 0$ the unique message has no distinct second preimage, so every finder fails there.

The game and the requirement that every efficient finder have negligible success follow Boneh and Shoup (§8.11.1, Definition 8.6, p. 336). The bit-string setting, the unary parameter, the evaluator condition and the modelling of an efficient finder by one polynomial-time function of the target and a uniform tape of polynomial length are this definition's conventions.

## Remarks

Other pages state these related results: [collision resistance implies second-preimage resistance](of-collision-resistant.md), for families with a polynomial-time evaluator and collision-finder classes that admit the finders above, and [a finder of the form above wins with negligible probability](negligible.md) against a second-preimage-resistant family.

## Sources

- D. Boneh and V. Shoup, [*A Graduate Course in Applied Cryptography*](https://toc.cryptobook.us/book.pdf), version 0.6, January 2023, §8.11.1, Definition 8.6, p. 336 (the second-preimage game and its advantage); (8.17) and the sentence after it, p. 337 (for a compressing $H$, collision resistance implies second-preimage resistance, whatever the compression factor).
- J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 3rd edition, CRC Press, 2020, for second-preimage resistance (not read; unverified).
