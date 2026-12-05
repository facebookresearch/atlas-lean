# Integer smudging lemma for FHE circuit privacy

Adding uniform integer noise from $[-B_{\mathrm{sm}}, B_{\mathrm{sm}}]$ to a bounded noise value $|e| \le B$ masks $e$ within statistical distance at most $B / (2 B_{\mathrm{sm}} + 1)$, flooding the decryption noise in FHE circuit-privacy proofs.

Let $B \ge 0$ and $B_{\mathrm{sm}} \ge 1$ be integers, and let $U$ denote the uniform distribution on the integer interval $I = \{-B_{\mathrm{sm}}, \dots, B_{\mathrm{sm}}\}$ of cardinality $2 B_{\mathrm{sm}} + 1$.

**Lemma (Smudging lemma).**

1. For every fixed integer $e \in \mathbb{Z}$ with $|e| \le B$, the shifted distribution $e + U$ and the unshifted distribution $U$ satisfy

$$
\Delta(e + U,\, U) = \frac{\min(|e|,\, 2 B_{\mathrm{sm}} + 1)}{2 B_{\mathrm{sm}} + 1} \le \frac{B}{2 B_{\mathrm{sm}} + 1}.
$$

2. For any integer dimension $m \ge 1$ and fixed vector $e \in \mathbb{Z}^m$ with $\|e\|_\infty \le B$, adding an independent coordinatewise uniform vector $u \leftarrow U^m$ yields

$$
\Delta(e + U^m,\, U^m) \le \frac{m B}{2 B_{\mathrm{sm}} + 1}.
$$

In FHE circuit-privacy constructions, adding super-polynomially larger uniform smudging noise ($m B / B_{\mathrm{sm}} = \mathrm{negl}(\lambda)$, with $B + B_{\mathrm{sm}}$ still below the decryption threshold) statistically floods the decryption-noise component once all remaining ciphertext components are rendered independent of the evaluated circuit (for example via leftover-hash re-randomization or randomized sanitization).

## Proof sketch

For (1), both $U$ and $e + U$ place probability mass $1 / (2 B_{\mathrm{sm}} + 1)$ on every point of their respective support intervals of size $2 B_{\mathrm{sm}} + 1$. The symmetric difference between $I$ and $e + I$ has size $2 \min(|e|, 2 B_{\mathrm{sm}} + 1)$, so half the $\ell_1$-distance equals $\min(|e|, 2 B_{\mathrm{sm}} + 1) / (2 B_{\mathrm{sm}} + 1)$, which is at most $B / (2 B_{\mathrm{sm}} + 1)$. Part (2) follows by subadditivity of statistical distance across $m$ independent product coordinates.

## Depends on

- [Statistical distance bounds advantage](../../../security-games/games-and-advantages/advantage-map-le-dist.md)
- [Statistical circuit privacy of homomorphic evaluation](../../../privacy-preserving-machine-learning/inference-security-models/homomorphic-circuit-privacy.md)

## Proof depends on

- [Statistical distance bounds advantage](../../../security-games/games-and-advantages/advantage-map-le-dist.md)
- [Hybrid argument](../../../security-games/games-and-advantages/advantage-le-sum.md)

## Sources

- G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, "Multiparty Computation with Low Communication, Computation and Interaction via Threshold FHE", *EUROCRYPT 2012*, LNCS 7237, Lemma 2.1 ([DOI 10.1007/978-3-642-29011-4_29](https://doi.org/10.1007/978-3-642-29011-4_29)).
- L. Ducas and D. Stehlé, "Sanitization of FHE Ciphertexts", *EUROCRYPT 2016*, LNCS 9665, Section 2 ([DOI 10.1007/978-3-662-49890-3_12](https://doi.org/10.1007/978-3-662-49890-3_12)).
