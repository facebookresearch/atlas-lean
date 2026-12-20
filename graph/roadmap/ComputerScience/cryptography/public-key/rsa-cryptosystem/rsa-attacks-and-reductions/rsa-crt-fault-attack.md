# Fault attack on RSA-CRT signing

**Setting.** Let $(p, q, e, d)$ be an RSA key with modulus $N = pq$: $p$ and $q$ are distinct primes and $e$ and $d$ are natural numbers with $ed \equiv 1$ modulo $p - 1$ and modulo $q - 1$, as when $ed \equiv 1 \pmod{\varphi(N)}$. Suppose that $p$ and $q$ are odd, and let $u$ be an integer with $qu \equiv 1 \pmod p$, an inverse of $q$ modulo $p$. For integers $x_p$ and $x_q$ let

$$\sigma(x_p, x_q) = x_q + q\,\bigl(u\,(x_p - x_q) \bmod p\bigr),$$

where $a \bmod m$ is the least nonnegative residue of $a$ modulo $m$; this is Garner's recombination of a residue modulo $p$ and a residue modulo $q$. RSA-CRT signs an integer $h$ by computing the halves $x_p = h^{d \bmod (p-1)} \bmod p$ and $x_q = h^{d \bmod (q-1)} \bmod q$ and recombining them as $\sigma(x_p, x_q)$.

**Theorem.** Let $h$ be an integer and let $x_p$ and $x_q$ be the two halves above. Then:

1. the residue of $\sigma(x_p, x_q)$ modulo $N$ is the [RSA-CRT decryption](../crt-decrypt.md) of the residue of $h$ modulo $N$ with the exponents $d \bmod (p-1)$ and $d \bmod (q-1)$ (it is [correct](../crt-decrypt-eq.md) for the reduced exponents), and $\sigma(x_p, x_q) = h^{d} \bmod N$;
2. for all integers $x_p'$ and $x_q'$ with $x_q' \equiv h^{d} \pmod q$ and $x_p' \not\equiv h^{d} \pmod p$, that is, a fault that corrupts only the half modulo $p$, the faulty output $\sigma' = \sigma(x_p', x_q')$ satisfies

    $$\gcd\bigl(\sigma'^{\,e} - h,\ N\bigr) = q.$$

The message $h$ need not be coprime to $N$. So one faulty signature of a known message factors the modulus.

## Sources

- D. Boneh, R. A. DeMillo and R. J. Lipton, "On the Importance of Checking Cryptographic Protocols for Faults", Advances in Cryptology (EUROCRYPT 1997), LNCS 1233, 1997.
- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023.
