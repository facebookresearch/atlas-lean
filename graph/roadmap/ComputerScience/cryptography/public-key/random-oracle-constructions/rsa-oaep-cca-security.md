# RSA-OAEP is IND-CCA2 secure under the RSA assumption

Fujisaki, Okamoto, Pointcheval and Stern proved that OAEP padding gives chosen-ciphertext security in the random oracle model from partial-domain one-wayness of the permutation, and that RSA has that property.

**Theorem (Fujisaki–Okamoto–Pointcheval–Stern, 2004).** Let $k, k_0, k_1, n$ be positive integers with $n + k_0 + k_1 = k$, let $G : \{0,1\}^{k_0} \to \{0,1\}^{n + k_1}$ and $H : \{0,1\}^{n + k_1} \to \{0,1\}^{k_0}$ be random oracles, and let $f$ be a trapdoor permutation family on $\{0,1\}^k$. OAEP encrypts $m \in \{0,1\}^n$ by choosing $r \in \{0,1\}^{k_0}$ uniformly, setting $s = (m \Vert 0^{k_1}) \oplus G(r)$ and $t = r \oplus H(s)$, and outputting $f(s \Vert t)$. (a) Let $A$ be an IND-CCA2 adversary running in time $t$, making at most $q_D$ decryption queries, $q_G$ queries to $G$ and $q_H$ queries to $H$, with advantage $\varepsilon$. Then there is an algorithm that, given $f(s \Vert t)$ for uniformly random $s \Vert t$, outputs a list of $q_H$ strings containing $s$ with probability at least

$$
\frac{\varepsilon}{2} - \frac{q_D q_G + q_D + q_G}{2^{k_0}} - \frac{q_D}{2^{k_1}},
$$

running in time $t + q_G q_H (T_f + O(1))$, where $T_f$ is the time to evaluate $f$; thus OAEP is IND-CCA2 secure in the random oracle model whenever $f$ is set partial-domain one-way. (b) RSA partial-domain lemma. Let $N$ be a $k$-bit RSA modulus with public exponent $e$, and identify $x \in \mathbb{Z}_N$ with its $k$-bit binary representation. Suppose an algorithm, given $y = x^e \bmod N$ for uniform $x \in \mathbb{Z}_N^*$, outputs in time $t'$ a list of $q_H$ strings containing the top $k - k_0$ bits of $x$ with probability $\varepsilon'$. Then there is an RSA inverter with success probability at least $\varepsilon' (\varepsilon' - 2^{2 k_0 - k + 6})$ in time $2 t' + q_H^2 \cdot O(k^3)$.

(c) RSA-OAEP, quoted with the source's caveat. The source's Theorem 2 combines (a) and (b) into the IND-CCA2 security of RSA-OAEP in the random oracle model under the RSA assumption. In the asymptotic form, $k$, $k_0$ and $k_1$ are functions of a security parameter $\lambda$ with $2^{-k_0}$ and $2^{-k_1}$ negligible and $k - 2k_0 = \omega(\log \lambda)$. A gap $k > 2k_0$ alone does not suffice: for $k = 2k_0 + 1$ the loss term $2^{2k_0 - k + 6}$ equals $32$ and the bound in (b) is vacuous. The combination is not a mechanical consequence of (a). In (a) the masked string $s \Vert t$ is a uniform-looking element of $\{0,1\}^k$, always in the domain of a permutation of $\{0,1\}^k$. RSA, however, is a permutation of $\mathbb{Z}_N$ with $N < 2^k$, so for a positive fraction of choices the integer $s \Vert t$ is not in $\mathbb{Z}_N$, and the challenge distribution of (b) is uniform on $\mathbb{Z}_N^*$. Remark 2 after Theorem 2 of the source addresses this discrepancy between the OAEP output space and the RSA domain. No particular total RSA encoding is asserted here, and the corollary is stated only as the source's Theorem 2 under the conventions and caveat of that remark.

## Expansion

Part (a) is a sequence of games in which the decryption oracle is simulated without the trapdoor by searching the lists of $G$ and $H$ queries for a pair consistent with the queried ciphertext; the simulation fails only when the adversary produces a valid ciphertext without having queried $H$ on the relevant $s$, which is bounded by the terms with denominators $2^{k_0}$ and $2^{k_1}$. Since the challenge plaintext is masked by $G(r)$, an adversary that never queries $H$ on the challenge $s$ has advantage close to zero, so the list of $H$ queries contains $s$ with probability about $\varepsilon/2$. Part (b) uses the random self-reducibility of RSA: running the set partial-domain algorithm on $y = x^e$ and on $y a^e = (xa)^e$ for uniform $a \in \mathbb{Z}_N^*$ yields candidate lists for the top $k - k_0$ bits of $x$ and of $xa \bmod N$, and a lattice reduction in dimension two recovers the full preimage, which fails with probability at most $2^{2 k_0 - k + 6}$.

Key unstated prerequisites needed before this node is ready for formalization:

- OAEP with explicit lengths $n + k_0 + k_1 = k$ and random oracles $G$ and $H$ with the stated domains and ranges.
- The set partial-domain one-wayness problem and the IND-CCA2 game in the random oracle model.
- The two-dimensional lattice argument that reduces RSA inversion to partial-domain inversion, with loss $2^{2k_0 - k + 6}$, and the growth condition $k - 2k_0 = \omega(\log \lambda)$ for the asymptotic corollary.
- The encoding of OAEP outputs into $\mathbb{Z}_N$ for RSA, and the source's treatment of the discrepancy between $\{0,1\}^k$ and $\mathbb{Z}_N$ (Remark 2 after Theorem 2).

## Depends on

- [The random oracle model](the-random-oracle-model.md)
- [Trapdoor permutations](../hardness-assumptions/trapdoor-permutations.md)

## Proof depends on

- [The random oracle model](the-random-oracle-model.md)
- [Trapdoor permutations](../hardness-assumptions/trapdoor-permutations.md)

## Sources

- E. Fujisaki, T. Okamoto, D. Pointcheval and J. Stern, "RSA-OAEP Is Secure under the RSA Assumption", J. Cryptology 17(2) (2004), 81–104, [https://doi.org/10.1007/s00145-002-0204-y](https://doi.org/10.1007/s00145-002-0204-y) (Theorem 1, the reduction of IND-CCA2 security of OAEP to set partial-domain one-wayness with the stated additive terms; Lemma 4 and the proof of Theorem 2, the reduction of RSA inversion to set partial-domain inversion with loss $2^{2k_0-k+6}$; Theorem 2 with Remark 2, the RSA-OAEP security statement and the encoding discrepancy between $k$-bit strings and $\mathbb{Z}_N$).
