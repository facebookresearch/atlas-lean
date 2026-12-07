# Feldman's verifiable secret sharing scheme

Publishing group-exponent commitments $C_j = g^{a_j}$ to the coefficients of a Shamir sharing polynomial enables non-interactive share verification against a malicious dealer while hiding the secret under the discrete logarithm assumption.

Let $\mathbb{G}$ be a cyclic group of prime order $q$ with generator $g$, and let $1 \le t < n < q$ with distinct nonzero party indices $1, \dots, n \in \mathbb{F}_q^\times$. To share a secret $s \in \mathbb{F}_q$, the dealer samples a random degree-$t$ polynomial $f(X) = s + \sum_{j=1}^t a_j X^j \in \mathbb{F}_q[X]$, broadcasts the commitments $C_0 = g^s$ and $C_j = g^{a_j}$ for $1 \le j \le t$, and sends share $s_i = f(i) \in \mathbb{F}_q$ privately to party $P_i$. Party $P_i$ verifies its share by checking

$$
g^{s_i} = \prod_{j=0}^t C_j^{i^j},
$$

and raises a public complaint if the check fails (with the dealer disqualified if more than $t$ complaints or an invalid public response occur).

**Theorem (Feldman).** For $t < n/2$ (with a broadcast channel):

1. (*Correctness and binding*) Every honest share satisfies the check; if the dealer is not disqualified, the honest parties' verified shares lie on the unique degree-$t$ polynomial determined by the discrete logarithms of $(C_0, \dots, C_t)$, so reconstruction uniquely recovers $s^* = \log_g C_0$.
2. (*Computational privacy*) For any secret $s$, the view of any coalition of at most $t$ parties is identically simulatable given only $(g, g^s)$; in particular, for a uniformly random secret $s \leftarrow \mathbb{F}_q$, no PPT coalition of at most $t$ parties computes $s$ with non-negligible probability under the discrete logarithm assumption in $\mathbb{G}$.

## Proof sketch

Since $g$ generates $\mathbb{G}$, writing $C_j = g^{a_j^*}$ uniquely defines a degree-$t$ polynomial $f^*(X) = \sum_{j=0}^t a_j^* X^j \in \mathbb{F}_q[X]$. The verification equation holds for $s_i$ if and only if $s_i = f^*(i) \bmod q$. Because at least $n - t \ge t + 1$ honest parties verify their shares, Lagrange interpolation uniquely recovers $f^*(0) = a_0^*$. For privacy given $C_0 = g^s$ and $t$ shares $\{s_i\}_{i \in T}$ ($|T| = t$), Lagrange interpolation in the exponent computes all remaining commitments $C_1, \dots, C_t$ directly from $C_0$ and $\{g^{s_i}\}_{i \in T}$ without knowing $s$, simulating the adversary's full view identically from $(g, g^s)$.

## Depends on

- [Shamir threshold secret sharing](shamir-secret-sharing.md)
- [Verifiable secret sharing](../verifiable-secret-sharing.md)
- [Discrete-logarithm advantage](../../../lattice-post-quantum-and-advanced-encryption/hardness-assumptions/dlog-advantage.md)
- [Lagrange interpolation in the exponent](../../../public-key-encryption-and-key-exchange/discrete-logarithm-and-diffie-hellman-problems/diffie-hellman-problem-variants-and-attacks/lagrange-interpolation-in-the-exponent.md)

## Proof depends on

- [Shamir threshold secret sharing](shamir-secret-sharing.md)
- [Linearity, multiplicativity and privacy of Shamir sharing](shamir-sharing-properties.md)
- [Lagrange interpolation in the exponent](../../../public-key-encryption-and-key-exchange/discrete-logarithm-and-diffie-hellman-problems/diffie-hellman-problem-variants-and-attacks/lagrange-interpolation-in-the-exponent.md)
- [Discrete-logarithm advantage](../../../lattice-post-quantum-and-advanced-encryption/hardness-assumptions/dlog-advantage.md)

## Sources

- P. Feldman, "A practical scheme for non-interactive verifiable secret sharing", *FOCS 1987*, pp. 427–438 ([DOI 10.1109/sfcs.1987.4](https://doi.org/10.1109/sfcs.1987.4)).
