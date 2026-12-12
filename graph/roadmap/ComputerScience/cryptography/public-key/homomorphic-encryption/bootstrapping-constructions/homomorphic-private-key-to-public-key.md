# Homomorphic encryption: from private-key to public-key

Rothblum showed that any private-key encryption scheme able to evaluate addition modulo two compactly can be turned into a public-key encryption scheme, so such homomorphism already yields public-key cryptography.

**Theorem (Rothblum, 2011).** Let $(\mathrm{Gen}, \mathrm{Enc}, \mathrm{Dec}, \mathrm{Eval})$ be a CPA-secure private-key bit-encryption scheme with security parameter $\lambda$, and let $m = m(\lambda)$ be a polynomial. Assume: (i) for every subset $S \subseteq [m]$, evaluating the parity function on the ciphertexts indexed by $S$ decrypts to the parity of the corresponding plaintexts, except with negligible probability; and (ii) compactness: every such evaluated ciphertext has length at most $\ell(\lambda)$, where $m(\lambda) - \ell(\lambda) \ge \omega(\log \lambda)$. Define a public-key scheme: the public key is $(r_1, \dots, r_m, c_1, \dots, c_m)$ with $r_i$ uniform bits and $c_i = \mathrm{Enc}_{sk}(r_i)$, and the secret key is $sk$. To encrypt $b \in \{0,1\}$, choose $S \subseteq [m]$ uniformly among the subsets with $\bigoplus_{i \in S} r_i = b$ (output a failure symbol if no such subset exists, which happens only when all $r_i = 0$ and $b = 1$, with probability $2^{-m}$ over key generation), and output $\mathrm{Eval}(\oplus, (c_i)_{i \in S})$; decrypt with $\mathrm{Dec}_{sk}$. Then this public-key scheme is correct except with negligible probability and is semantically secure.

## Expansion

Correctness is assumption (i). For security, first replace each $c_i$ by an encryption of $0$; by CPA security of the private-key scheme this changes the adversary's view only negligibly, even though the $r_i$ remain public. In the modified experiment the evaluated ciphertext is a function of $S$, the ciphertexts and the evaluation coins, independent of $r = (r_1, \dots, r_m)$, and it has at most $\ell$ bits. For $S$ uniform in $\{0,1\}^m$, the conditional min-entropy of $S$ given the ciphertext is at least $m - \ell$, so by the leftover hash lemma applied to the inner-product hash $S \mapsto \langle r, S \rangle$ with public seed $r$, the parity bit is statistically close to uniform given $(r, \text{ciphertext})$, within $2^{-(m - \ell)/2}$. Hence the ciphertext distributions conditioned on $b = 0$ and $b = 1$ are statistically close, and switching back to the real ciphertexts completes the argument.

Key unstated prerequisites needed before this node is ready for formalization:

- CPA security of private-key bit encryption and homomorphic evaluation of parity on subsets.
- Compactness quantified as a gap $m - \ell \ge \omega(\log \lambda)$ between the subset entropy and the evaluated ciphertext length.
- The leftover hash lemma for the inner-product hash family.

## Depends on

- [Fully Homomorphic](../fully-homomorphic.md)

## Proof depends on

- [Fully Homomorphic](../fully-homomorphic.md)

## Sources

- R. Rothblum, "Homomorphic Encryption: From Private-Key to Public-Key", Theory of Cryptography – TCC 2011, LNCS 6597, 219–234, [https://doi.org/10.1007/978-3-642-19571-6_14](https://doi.org/10.1007/978-3-642-19571-6_14) (the main theorem and its construction).
