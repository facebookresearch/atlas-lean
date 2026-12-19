# Improved exact security of full-domain-hash signatures

Coron improved the security reduction for full-domain-hash RSA signatures so that the loss is proportional to the number of signing queries rather than the number of hash queries.

**Theorem (Coron, 2000).** Let $N$ be a $k$-bit RSA modulus with public exponent $e$ and private exponent $d$. Let FDH be the signature scheme that signs $m$ as $H(m)^d \bmod N$, where $H : \{0,1\}^* \to \mathbb{Z}_N^*$ is a random oracle. Suppose a forger runs in time $t$, makes at most $q_{\mathrm{hash}}$ hash queries and at most $q = q_{\mathrm{sig}}$ signing queries, and outputs a valid signature on a message it did not submit for signing with probability $\varepsilon$. Then there is an algorithm that, given $(N, e)$ and a uniform $y \in \mathbb{Z}_N^*$, outputs $y^{d} \bmod N$ with probability at least

$$
\varepsilon_{\mathrm{inv}} \ge \max_{0 \le p \le 1} p^{q}(1-p)\,\varepsilon = \frac{\varepsilon}{q + 1} \Big(1 - \frac{1}{q + 1}\Big)^{q} \ge \frac{\varepsilon}{\exp(1)\,(q + 1)}
$$

(for $q = 0$ take $p = 0$, so the bound is $\varepsilon$), in time at most $t + (q_{\mathrm{hash}} + q + 1) \cdot O(k^3)$; here $\exp(1)$ is Euler's number, not the public exponent. Consequently, if no algorithm running in time $t + (q_{\mathrm{hash}} + q + 1) \cdot O(k^3)$ inverts RSA on uniform inputs with probability $\varepsilon'$ or more, then every such forger has $\varepsilon < \exp(1)\,(q+1)\,\varepsilon'$, a bound independent of $q_{\mathrm{hash}}$.

## Expansion

Assume without loss of generality that the forger queries $H$ on every message before signing or forging it; the reduction enforces this by making the hash query itself, which is why the time bound counts $q_{\mathrm{hash}} + q + 1$ programmed answers, including lookups the forger did not make. Given $y$, the reduction answers each new hash query independently: with probability $p$ it returns $r^e$ for a fresh uniform $r \in \mathbb{Z}_N^*$, which it can later sign as $r$, and with probability $1 - p$ it returns $y r^e$. Every answer is uniform in $\mathbb{Z}_N^*$, so the simulation of $H$ is perfect, and signing queries on messages of the first class are answered correctly. The reduction succeeds if every signed message is of the first class and the forged message is of the second. Because the class choices are independent of the forger's view, this happens with probability at least $p^{q}(1 - p)\,\varepsilon$; then the forged signature $\sigma$ satisfies $\sigma^e = y r^e$, so $\sigma r^{-1}$ is the $e$-th root of $y$. For $q \ge 1$, choosing $p = q/(q + 1)$ maximizes $p^{q}(1 - p)$ and gives the bound, using $(1 - 1/(q+1))^{q} \ge 1/\exp(1)$. For $q = 0$ no signing query has to be answered, all hash answers embed $y$, and the success probability is $\varepsilon$, with no $0^0$ convention needed. The produced inverter's success and running time are new quantities; they are not the budget in a hardness assumption, which enters only in the corollary.

Key unstated prerequisites needed before this node is ready for formalization:

- Existential unforgeability under adaptive chosen-message attacks in the random oracle model, with separate counts of hash and signing queries.
- Programming a random oracle with a biased choice between two answer types, with lookups charged for every signed or forged message.
- The optimization of $p^{q}(1-p)$, the case $q = 0$, and the inequality $(1 - 1/(q+1))^{q} \ge 1/\exp(1)$.

## Depends on

- [Full-domain-hash signatures](full-domain-hash-signatures.md)
- [The random oracle model](the-random-oracle-model.md)

## Proof depends on

- [Full-domain-hash signatures](full-domain-hash-signatures.md)
- [The random oracle model](the-random-oracle-model.md)

## Sources

- J.-S. Coron, "On the exact security of full domain hash", Advances in Cryptology – CRYPTO 2000, LNCS 1880, 229–235, [https://doi.org/10.1007/3-540-44598-6_14](https://doi.org/10.1007/3-540-44598-6_14) (the main theorem on the security of FDH and its proof).
