# Full composability of bootstrapping in the perfect-correctness case

Fix a function family $F$ on a message space $M$ and an injective key encoding $\psi:K\to M^k$. Suppose the base evaluator accepts, for each $f:M^w\to M$ in $F$ and $w$-tuple $c$ of ciphertexts, a description of the corresponding augmented decryption function $g_{f,c}:M^k\to M$ required by Micciancio's construction. On an encoded key under which all entries of $c$ decrypt to messages, its value is $f$ applied to those messages. Assume perfect validity of the base scheme and perfect homomorphic correctness for these supported functions. The scheme that publishes componentwise encryptions of $\psi(sk)$ and uses them to evaluate $g_{f,c}$ is then perfectly valid, fully composable for $F$ with perfect correctness, and perfectly homomorphically correct for $F$. These are correctness conclusions; they do not require circular security.

## Proof sketch

Write $u=\mathrm{Enc}^*(pk,\psi(sk))$ for the public tuple. Ordinary encryption and decryption use the original algorithms, so fresh decryption remains correct. Now fix $c$ whose entries all decrypt under $sk$ to messages. The base evaluator runs on $u$, a fresh encryption of the encoded key, so its output decrypts to $g_{f,c}(\psi(sk))$. By the defining value of $g_{f,c}$, this is $f(\mathrm{Dec}^*(sk,c))$, as full composability requires. Applied to fresh inputs this also gives homomorphic correctness.

## Depends on

- [Bootstrapped evaluation on an encrypted key encoding](bootstrapped-evaluation.md)
- [Full composability on decryptable ciphertexts](full-composability.md)
- [Homomorphic correctness on fresh encryptions](fresh-input-correctness.md)

## Proof depends on

- [Full composability implies correctness on fresh encryptions in the perfect case](fresh-correctness-from-composability.md)

## Sources

- Daniele Micciancio, [*Fully Composable Homomorphic Encryption*](https://cic.iacr.org/p/2/1/1/pdf), *IACR Communications in Cryptology* 2(1) (2025), §2, p. 6 (perfect-correctness convention); §3, Theorem 1, p. 10; §4, Definition 10 and the correctness part of Theorem 6, pp. 16–17.
