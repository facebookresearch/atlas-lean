# Full composability implies correctness on fresh encryptions in the perfect case

Let $(\mathrm{Gen},\mathrm{Enc},\mathrm{Dec},\mathrm{Eval})$ be fully composable for a family $F$ under the perfect-correctness convention: fresh decryptions are correct with probability one, and evaluation commutes with decryption on every decryptable input tuple with probability one. Then the scheme is perfectly homomorphically correct for $F$. For each $f:M^w\to M$ in $F$ and each $m\in M^w$, evaluating $f$ on componentwise fresh encryptions of $m$ decrypts to $f(m)$ with probability one.

## Proof sketch

For a generated key pair $(sk,pk)$, let $c=\mathrm{Enc}^*(pk,m)$. By validity its componentwise decryption is $m$. Full composability therefore identifies the decryption of $\mathrm{Eval}(pk,f,c)$ with $f(m)$.

## Depends on

- [Full composability on decryptable ciphertexts](full-composability.md)
- [Homomorphic correctness on fresh encryptions](fresh-input-correctness.md)

## Proof depends on

None.

## Sources

- Daniele Micciancio, [*Fully Composable Homomorphic Encryption*](https://cic.iacr.org/p/2/1/1/pdf), *IACR Communications in Cryptology* 2(1) (2025), §2, p. 6 (perfect-correctness convention); §3, Theorem 1 and its proof, p. 10.
