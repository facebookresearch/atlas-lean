# Soundness and completeness of the k-bit decomposition range-check gadget

Over a prime field $\mathbb{F}_p$, the $k$-bit decomposition gadget $x = \sum_{i=0}^{k-1} 2^i b_i$ with $b_i(b_i - 1) = 0$ is complete, sound, and strongly witness-deterministic for $x \in \{0, \dots, 2^k - 1\}$ if and only if $2^k \le p$ (with wraparound collisions once $2^k > p$).

Let $p$ be a prime and $k \ge 1$ an integer. Consider the $k$-bit range-check gadget $\mathcal{C}_{\mathrm{range}, k}$ over $\mathbb{F}_p$ on input $x \in \mathbb{F}_p$ and witness bits $(b_0, \dots, b_{k-1}) \in \mathbb{F}_p^k$ given by the $k + 1$ polynomial constraints

$$
b_i(b_i - 1) = 0 \quad (0 \le i < k), \qquad x = \sum_{i=0}^{k-1} 2^i b_i \quad (\text{in } \mathbb{F}_p).
$$

**Theorem.**

1. **Exact soundness, completeness, and uniqueness when $2^k \le p$:** Identifying each canonical residue $u \in \{0, 1, \dots, p - 1\}$ with $u \bmod p \in \mathbb{F}_p$, if $2^k \le p$ then $\mathcal{C}_{\mathrm{range}, k}$ is complete and sound for the range predicate $x \in \{0, 1, \dots, 2^k - 1\} \bmod p$, and for every accepted $x$ the bit vector $(b_0, \dots, b_{k-1}) \in \{0, 1\}^k$ is **unique** (strong witness determinism).
2. **Modulus wraparound when $2^k > p$:** If $2^k > p$ (for instance $k = \lceil \log_2 p \rceil$ on a non-power-of-two prime $p$), then $p < 2^k$ has a binary representation $p = \sum_{i=0}^{k-1} 2^i c_i$ with $c_i \in \{0, 1\}$, so $x = 0 \in \mathbb{F}_p$ admits at least two distinct valid bit witnesses $(0, \dots, 0)$ and $(c_0, \dots, c_{k-1})$, breaking strong determinism (and enabling aliasing bugs whenever downstream constraints read the bits $(b_0, \dots, b_{k-1})$ as a canonical integer in $[0, p)$ without an additional $< p$ check).

## Proof sketch

Since $\mathbb{F}_p$ is an integral domain, $b_i(b_i - 1) = 0$ restricts every $b_i$ to $\{0, 1\}$. Over $\mathbb{Z}$, the map $\phi : \{0, 1\}^k \to \{0, \dots, 2^k - 1\}$ given by $\phi(b) = \sum_{i=0}^{k-1} 2^i b_i$ is a bijection by uniqueness of binary representation. Reducing modulo $p$ remains injective on $\{0, \dots, 2^k - 1\}$ iff $2^k \le p$, establishing completeness, soundness, and strong determinism for $2^k \le p$. Conversely, when $2^k > p$, both $0$ and $p$ belong to $\{0, \dots, 2^k - 1\}$ and map to $0 \bmod p$, producing two distinct binary witnesses for $x = 0$.

## Depends on

- [Soundness of the quadratic binary-check gadget over an integral domain](binary-check-gadget-soundness-over-prime-field.md)
- [Malicious non-binary witness when omitting booleanity in 2-bit decomposition](unconstrained-two-bit-decomposition-witness.md)
- [Completeness, soundness, and determinism of ZK arithmetic circuits](circuit-completeness-soundness-determinism.md)

## Proof depends on

- [Soundness of the quadratic binary-check gadget over an integral domain](binary-check-gadget-soundness-over-prime-field.md)
- [Completeness, soundness, and determinism of ZK arithmetic circuits](circuit-completeness-soundness-determinism.md)

## Sources

- A. Kosba, C. Papamanthou, and E. Shi, "xJsnark: A Framework for Efficient Verifiable Computation", *2018 IEEE Symposium on Security and Privacy (S&P)*, IEEE, 2018, Section IV ([DOI 10.1109/SP.2018.00018](https://doi.org/10.1109/SP.2018.00018)).
- S. Chaliasos et al., "SoK: What Don't We Know? Understanding Security Vulnerabilities in SNARKs", *USENIX Security Symposium 2024*, Section 4.1 ([USENIX Security 2024](https://www.usenix.org/conference/usenixsecurity24/presentation/chaliasos)).
