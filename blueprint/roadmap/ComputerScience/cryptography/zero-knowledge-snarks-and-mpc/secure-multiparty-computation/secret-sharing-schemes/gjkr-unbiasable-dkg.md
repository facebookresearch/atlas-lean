# GJKR unbiasable distributed key generation

Separating Pedersen-VSS secret sharing from a second public-key extraction phase eliminates rushing bias, producing a simulatable uniformly random discrete-log public key and threshold shares for $t < n/2$.

Let $\mathbb{G}$ be a cyclic group of prime order $q$ with independent generators $g, h$, and let $1 \le t < n/2$ ($n < q$). The *Gennaro–Jarecki–Krawczyk–Rabin (GJKR) DKG protocol* runs in two phases:

1. (*Secret generation via Pedersen VSS*) Each party $P_i$ runs Pedersen VSS on a random secret $z_i \in \mathbb{F}_q$ using polynomial pair $(f_i, r_i)$, establishing the qualified dealer set $\mathrm{QUAL}$ (after complaints and disqualifications) *before* any Feldman values $g^{z_i}$ are revealed. Party $P_j$'s final secret share is fixed as $x_j = \sum_{i \in \mathrm{QUAL}} f_i(j) \bmod q$, locking in $x = \sum_{i \in \mathrm{QUAL}} z_i$.
2. (*Public-key extraction*) Each $P_i \in \mathrm{QUAL}$ broadcasts Feldman commitments $A_{i, k} = g^{a_{i, k}}$ ($0 \le k \le t$). If any $P_i \in \mathrm{QUAL}$ fails Feldman verification against an honest party's share, honest parties jointly reconstruct $f_i$ (and hence $A_{i, 0} = g^{z_i}$) from their $n - t \ge t + 1$ valid Pedersen shares. The output public key is $Y = \prod_{i \in \mathrm{QUAL}} A_{i, 0} = g^x$.

**Theorem (Gennaro–Jarecki–Krawczyk–Rabin).** For $t < n/2$ under the discrete logarithm assumption in $\mathbb{G}$, GJKR DKG satisfies correctness, secrecy (the adversary's view is simulatable given only a target public key $Y \in \mathbb{G}$), and exact uniformity of the output public key $Y$ even against a rushing malicious adversary.

## Proof sketch

Because Phase 1 uses perfectly hiding Pedersen VSS, the adversary's choice of $\mathrm{QUAL}$ is statistically independent of the honest parties' secrets $\{z_i\}_{i \in \mathrm{Honest}}$. Once $\mathrm{QUAL}$ is fixed, Phase 2 never disqualifies any party in $\mathrm{QUAL}$ because any misbehaving dealer's polynomial is publicly reconstructed from the $\ge t + 1$ honest shares, guaranteeing $Y = g^x$ is uniform. For simulatability given an arbitrary target $Y \in \mathbb{G}$, the simulator runs Phase 1 honestly (learning all corrupted dealers' secrets from $t + 1$ honest shares). In Phase 2, because Phase 1 revealed no information about one chosen honest party $P^*$'s secret $z_*$, the simulator sets

$$
A_{*, 0} = Y \cdot \prod_{i \in \mathrm{QUAL} \setminus \{P^*\}} g^{-z_i}
$$

directly without rewinding or knowing $\log_g h$, and computes $A_{*, 1}, \dots, A_{*, t}$ matching the adversary's $t$ known shares of $P^*$ via Lagrange interpolation in the exponent.

## Depends on

- [Pedersen's information-theoretically hiding verifiable secret sharing](pedersen-verifiable-secret-sharing.md)
- [Key-biasing attack on Joint-Feldman (Pedersen) distributed key generation](pedersen-dkg-key-biasing-attack.md)
- [Lagrange interpolation in the exponent](../../../public-key-encryption-and-key-exchange/discrete-logarithm-and-diffie-hellman-problems/diffie-hellman-problem-variants-and-attacks/lagrange-interpolation-in-the-exponent.md)

## Proof depends on

- [Feldman's verifiable secret sharing scheme](feldman-verifiable-secret-sharing.md)
- [Pedersen's information-theoretically hiding verifiable secret sharing](pedersen-verifiable-secret-sharing.md)
- [Lagrange interpolation in the exponent](../../../public-key-encryption-and-key-exchange/discrete-logarithm-and-diffie-hellman-problems/diffie-hellman-problem-variants-and-attacks/lagrange-interpolation-in-the-exponent.md)
- [Discrete-logarithm advantage](../../../lattice-post-quantum-and-advanced-encryption/hardness-assumptions/dlog-advantage.md)

## Sources

- R. Gennaro, S. Jarecki, H. Krawczyk, and T. Rabin, "Secure Distributed Key Generation for Discrete-Log Based Cryptosystems", *Journal of Cryptology* 20(1), 2007, Theorem 1 ([DOI 10.1007/s00145-006-0347-3](https://doi.org/10.1007/s00145-006-0347-3)).
