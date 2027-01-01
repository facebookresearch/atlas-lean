# RSA moduli sharing a prime are factored by their gcd

If two RSA moduli are $p q_1$ and $p q_2$ for primes with $q_1 \ne q_2$, their gcd is $p$, and dividing each modulus by it gives $q_1$ and $q_2$, so one gcd factors both moduli.

**Theorem.** Let $k_1$ and $k_2$ be [RSA keys](../key.md) with moduli $N_1$ and $N_2$, and suppose that $N_1 = p q_1$ and $N_2 = p q_2$ for primes $p$, $q_1$ and $q_2$ with $q_1 \ne q_2$. Then

$$
\gcd(N_1, N_2) = p, \qquad N_1 / \gcd(N_1, N_2) = q_1, \qquad N_2 / \gcd(N_1, N_2) = q_2 .
$$

## Remarks

The source's claims beyond the statement above.

- [The gcd of two natural numbers is computable in polynomial time in the length of their binary encodings](../gcd-n-eq-of-shared-prime-poly-time.md). "In contrast to factoring, the greatest common divisor (GCD) of two integers can be computed very efficiently using Euclid's algorithm" (Heninger et al., Section 3.3).
- "This asymmetry leads to a well-known vulnerability: if an attacker can find two distinct RSA moduli $N_1$ and $N_2$ that share a prime factor $p$ but have different second prime factors $q_1$ and $q_2$, then the attacker can easily factor both moduli by computing their GCD, $p$, and dividing to find $q_1$ and $q_2$" (Section 2.1).

## Sources

- N. Heninger, Z. Durumeric, E. Wustrow and J. A. Halderman, "Mining Your Ps and Qs: Detection of Widespread Weak Keys in Network Devices", Proceedings of the 21st USENIX Security Symposium, 2012, Sections 2.1 and 3.3, <https://www.usenix.org/system/files/conference/usenixsecurity12/sec12-final228.pdf>.
