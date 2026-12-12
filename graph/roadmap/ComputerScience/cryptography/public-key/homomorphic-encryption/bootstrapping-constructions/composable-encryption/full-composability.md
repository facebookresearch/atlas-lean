# Full composability on decryptable ciphertexts

Let $(\mathrm{Gen},\mathrm{Enc},\mathrm{Dec},\mathrm{Eval})$ have message space $M$, ciphertext space $C$ and function family $F$. Decryption returns either a message or a failure symbol $\bot\notin M$. Micciancio calls the scheme *fully composable* when both of the following correctness conditions hold.

1. The underlying encryption scheme is valid: for each $m\in M$, decrypting a fresh encryption $\mathrm{Enc}(pk,m)$ with the matching secret key $sk$ returns $m$ with overwhelming probability over key generation and encryption.
2. For every $f:M^w\to M$ in $F$ and every tuple $c\in C^w$ whose componentwise decryption $\mathrm{Dec}^*(sk,c)$ lies in $M^w$, evaluation satisfies

    $$
    \mathrm{Dec}(sk,\mathrm{Eval}(pk,f,c))=f(\mathrm{Dec}^*(sk,c))
    $$

    with overwhelming probability. Definition 6 takes $(sk,pk)\leftarrow\mathrm{Gen}(\kappa)$ and gives the probability over the randomness of key generation, encryption and evaluation, where $\kappa$ is the security parameter. Overwhelming means that the failure probability is negligible in $\kappa$.

The ciphertexts in the second condition need not be fresh encryptions. If some input decrypts to $\bot$, this condition puts no restriction on the result. It is not a security game and does not assert that messages are hidden.

## Depends on

- [Public evaluation on ciphertexts](public-evaluation.md)
- [Negligible advantage](../../../../security-games/asymptotic-security/negligible-adv.md)

## Proof depends on

None.

## Sources

- Daniele Micciancio, [*Fully Composable Homomorphic Encryption*](https://cic.iacr.org/p/2/1/1/pdf), *IACR Communications in Cryptology* 2(1) (2025), Definition 1, p. 6; §3, Definition 6, equation (3) and the discussion following it, pp. 9–10.
