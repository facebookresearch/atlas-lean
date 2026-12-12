# Public-key encryption resilient to key leakage

Naor and Segev showed that any universal hash proof system yields public-key encryption that remains semantically secure when the adversary learns a bounded amount of arbitrary information about the secret key.

**Theorem (Naor–Segev, 2012).** Let $\kappa$ be the security parameter. A hash proof system consists of a hard subset-membership problem, with a set $\mathcal{C}$ of ciphertexts containing a subset $\mathcal{V}$ of valid ciphertexts that is computationally indistinguishable from $\mathcal{C}$ when sampled with and without witnesses, a secret key $sk$ with projected public key $pk = \mu(sk)$, and a projective hash $\Lambda_{sk} : \mathcal{C} \to \Pi$ that for valid $C$ can also be computed from $pk$ and a witness for $C$. It is $\varepsilon$-universal if for every $pk$, every $C \in \mathcal{C} \setminus \mathcal{V}$ and every $\pi \in \Pi$, $\Pr[\Lambda_{sk}(C) = \pi \mid \mu(sk) = pk] \le \varepsilon$ over a uniformly chosen consistent $sk$. Let $\mathrm{Ext} : \Pi \times \{0,1\}^d \to \{0,1\}^m$ be an average-case $(\log(1/\varepsilon) - \lambda, \delta)$-strong extractor with $\delta$ negligible. Encrypt $M \in \{0,1\}^m$ by sampling a valid $C$ with a witness, a uniform seed $s$, and outputting $(C, s, \mathrm{Ext}(\Lambda_{sk}(C), s) \oplus M)$, computing $\Lambda_{sk}(C)$ from $pk$ and the witness; decrypt with $sk$. Then the scheme is semantically secure against $\lambda$-key-leakage chosen-plaintext attacks: the adversary receives $pk$, then chooses one efficiently computable function $f$ with $\lambda$-bit output and receives $f(sk)$, and only afterwards receives the challenge ciphertext; its advantage is at most negligible, assuming the subset-membership problem is hard. Instantiated with the leftover hash lemma, this tolerates any $\lambda \le \log(1/\varepsilon) - m - \omega(\log \kappa)$. Chosen-ciphertext variants require further structure and are separate results.

## Expansion

First replace the valid challenge $C^*$ by an invalid one, which the adversary cannot notice by hardness of subset membership; since the encryptor computes $\Lambda_{sk}(C^*)$ from the witness while the reduction computes it from $sk$, the two views agree. For invalid $C^*$, universality gives $\Lambda_{sk}(C^*)$ min-entropy at least $\log(1/\varepsilon)$ given $pk$ and $C^*$, and the $\lambda$ leaked bits, chosen before $C^*$ is seen, reduce its average-case conditional min-entropy by at most $\lambda$. The strong extractor then makes $\mathrm{Ext}(\Lambda_{sk}(C^*), s)$ $\delta$-close to uniform given everything the adversary sees, so the message is hidden. The relevant entropy is that of the hash proof value on invalid ciphertexts, not of $sk$ itself: padding $sk$ with unused bits raises its entropy without helping.

Key unstated prerequisites needed before this node is ready for formalization:

- Hash proof systems: subset-membership problems, projective hashing and $\varepsilon$-universality.
- Average-case conditional min-entropy, its chain rule for bounded leakage, and average-case strong extractors.
- The key-leakage CPA game with leakage chosen before the challenge.

## Depends on

- [Leftover hash lemma](../leftover-hash-lemma.md)

## Proof depends on

- [Cramer–Shoup is CCA secure under DDH and collision resistance](../../public-key/chosen-ciphertext-security/projective-hashing-and-cramer-shoup/cramer-shoup-cca-security.md)
- [Leftover hash lemma](../leftover-hash-lemma.md)

## Sources

- M. Naor and G. Segev, "Public-Key Cryptosystems Resilient to Key Leakage", SIAM J. Comput. 41(4) (2012), 772–814, [https://doi.org/10.1137/100813464](https://doi.org/10.1137/100813464) (the generic construction from universal hash proof systems and its security theorem for key-leakage CPA).
