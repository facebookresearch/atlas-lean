# Bootstrapped evaluation on an encrypted key encoding

Let $M,C,K$ be the message, ciphertext and secret-key spaces. Fix a family $F$ of functions $f:M^w\to M$ and an injective encoding $\psi:K\to M^k$. Micciancio's bootstrapping construction uses a base evaluator for a different family $F^\circ_\psi$. Its members $g_{f,c}$ are indexed by $f\in F$ and a tuple $c\in C^w$; their input is a string of $k$ message symbols. On the encoding of a key $s$ for which all the entries of $c$ decrypt to messages, the defining value is

$$
g_{f,c}(\psi(s))=f\bigl(\mathrm{Dec}(s,c_1),\ldots,\mathrm{Dec}(s,c_w)\bigr).
$$

Equation (4) specifies $\bot$ for an input outside the image of $\psi$. Assume the base scheme supports homomorphic evaluation of the family specified there.

Key generation draws $(sk,pk)$ from the base scheme and publishes $(pk,u)$, where $u=\mathrm{Enc}^*(pk,\psi(sk))$ consists of fresh componentwise encryptions. The secret key stays $sk$. Encryption discards $u$ and uses the base algorithm; decryption is unchanged. The new evaluator is

$$
\mathrm{Eval}^{\circ}((pk,u),f,c)=\mathrm{Eval}(pk,g_{f,c},u).
$$

Thus $c$ selects the function; the tuple on which the base evaluator runs is $u$ from the public key.

## Depends on

- [Homomorphic correctness on fresh encryptions](fresh-input-correctness.md)
- [Circular IND-CPA security for a key encoding](encoded-key-circular-security.md) (the augmented key generation and encryption algorithms, not their security)

## Proof depends on

None.

## Sources

- Daniele Micciancio, [*Fully Composable Homomorphic Encryption*](https://cic.iacr.org/p/2/1/1/pdf), *IACR Communications in Cryptology* 2(1) (2025), §4, Definition 10 and equation (4), p. 16; the construction is attributed there to Gentry.
