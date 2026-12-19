# Public evaluation on ciphertexts

Let $M$ be a message space, $C$ a ciphertext space, and $F$ a family of functions of finite arity: each $f$ in $F$ maps $M^w$ to $M$ for some $w\geq 0$. A *syntactically homomorphic encryption scheme* is a public-key encryption scheme $(\mathrm{Gen},\mathrm{Enc},\mathrm{Dec})$ with these message and ciphertext spaces, together with a public, possibly randomized algorithm $\mathrm{Eval}$. Given a public key $pk$, a description of $f$ and a tuple $c\in C^w$, the algorithm outputs a ciphertext $\mathrm{Eval}(pk,f,c)\in C$. This syntax alone says nothing about what that ciphertext decrypts to.

## Depends on

- [Public-key encryption scheme](../../../../security-games/generic-security-games/pkescheme.md)

## Proof depends on

None.

## Sources

- Daniele Micciancio, [*Fully Composable Homomorphic Encryption*](https://cic.iacr.org/p/2/1/1/pdf), *IACR Communications in Cryptology* 2(1) (2025), §2.2, Definition 4, pp. 8–9.
