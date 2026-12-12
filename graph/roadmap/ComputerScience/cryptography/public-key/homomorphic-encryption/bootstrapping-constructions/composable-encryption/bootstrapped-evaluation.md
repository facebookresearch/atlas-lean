# Bootstrapped evaluation on an encrypted key encoding

Micciancio's bootstrapping construction evaluates on an encrypted key rather than directly on the input ciphertexts. Let $M,C,K$ be the message, ciphertext and secret-key spaces, and let $\psi:K\to M^k$ be an injective encoding. For each supported operation $f:M^w\to M$ of the new scheme and each tuple $c\in C^w$, Definition 10 calls for an augmented decryption function $g_{f,c}$ for the base evaluator. Its input has $k$ message symbols. On $x=\psi(s)$, when all $c_i$ decrypt under $s$ to messages, equation (4) gives

$$
g_{f,c}(x)=f\bigl(\mathrm{Dec}(s,c_1),\ldots,\mathrm{Dec}(s,c_w)\bigr).
$$

Key generation draws $(sk,pk)$ from the base scheme and publishes $(pk,u)$, where $u=\mathrm{Enc}^*(pk,\psi(sk))$ consists of fresh componentwise encryptions. The secret key stays $sk$. Encryption uses only $pk$; decryption is unchanged. Given a supported description of $g_{f,c}$ for the base evaluator, the new evaluator returns $\mathrm{Eval}(pk,g_{f,c},u)$. The tuple $c$ selects the function; $u$ supplies its encrypted input.

## Interface to specify

Identify a source-backed description of the augmented functions that the base evaluator can take as input. Its interface in Definition 4 requires a function $M^k\to M$. Account separately for inputs outside $\psi(K)$, for which equation (4) writes the failure symbol $\bot$, and for encoded keys under which some $c_i$ decrypts to $\bot$. The valid-input identity above is the one used in the proof of Theorem 6; it specifies a value only when all those decryptions are messages.

## Depends on

- [Public evaluation on ciphertexts](public-evaluation.md)
- [Homomorphic correctness on fresh encryptions](fresh-input-correctness.md)
- [Circular IND-CPA security for a key encoding](encoded-key-circular-security.md) (the augmented key generation and encryption algorithms, not their security)

## Proof depends on

None.

## Sources

- Daniele Micciancio, [*Fully Composable Homomorphic Encryption*](https://cic.iacr.org/p/2/1/1/pdf), *IACR Communications in Cryptology* 2(1) (2025), §2, Definition 1, p. 6 (decryption failure); §2.2, Definition 4, p. 8 (evaluator syntax); §4, Definition 10, equation (4) and the proof of Theorem 6, pp. 16–17. The construction is attributed there to Gentry.
