# Malicious non-binary witness when omitting booleanity in 2-bit decomposition

Over any odd prime field $\mathbb{F}_p$, constraining a 2-bit range decomposition solely by $x = b_0 + 2 b_1$ without $b_i(b_i - 1) = 0$ admits the non-binary malicious witness $b_0 = 2, b_1 = -2^{-1} \bmod p$ for $x = 1$ and accepts every $x \in \mathbb{F}_p$.

Let $p$ be an odd prime (so $2 \neq 0$ in $\mathbb{F}_p$ with multiplicative inverse $2^{-1} = (p + 1)/2 \bmod p$), and consider the 2-bit range-decomposition circuit $\mathcal{C}_{2\text{-bit}}^{-}$ with input $x \in \mathbb{F}_p$, witness bits $(b_0, b_1) \in \mathbb{F}_p^2$, and the single linear constraint

$$
x = b_0 + 2 b_1 \qquad (\text{in } \mathbb{F}_p),
$$

omitting the quadratic booleanity constraints $b_0(b_0 - 1) = 0$ and $b_1(b_1 - 1) = 0$.

**Theorem.**

1. **Explicit malicious witness for $x = 1$:** Choosing $b_0 = 2 \bmod p$ and $b_1 = -2^{-1} = (p - 1)/2 \bmod p$ satisfies

$$
b_0 + 2 b_1 = 2 + 2(-2^{-1}) = 2 - 1 = 1 \qquad (\text{in } \mathbb{F}_p).
$$

For every odd prime $p \ge 3$, $b_0 = 2 \notin \{0, 1\}$ is non-binary; for every prime $p \ge 5$, **both** $b_0 = 2$ and $b_1 = (p - 1)/2$ lie strictly outside $\{0, 1\}$ (at $p = 3$, $b_0 = 2 \notin \{0, 1\}$ while $b_1 = 1$).
2. **Complete collapse of range soundness:** For **every** element $x \in \mathbb{F}_p$ and every choice of $b_0 \in \mathbb{F}_p$, setting $b_1 = (x - b_0) \cdot 2^{-1} \bmod p$ yields a satisfying witness $(b_0, b_1)$ of $x = b_0 + 2 b_1$. Thus $\mathcal{C}_{2\text{-bit}}^{-}$ admits exactly $p$ distinct witnesses for every $x \in \mathbb{F}_p$ and accepts all $p - 4$ out-of-range field elements $x \in \mathbb{F}_p \setminus \{0, 1, 2, 3\}$ whenever $p \ge 5$.

## Proof sketch

Since $p$ is odd, $\gcd(2, p) = 1$, so $2$ is a unit in $\mathbb{F}_p$ with inverse $2^{-1} = (p + 1)/2 \bmod p$ and $-2^{-1} = (p - 1)/2 \bmod p$. Substituting $(b_0, b_1) = (2, -2^{-1})$ gives $2 + 2(-2^{-1}) = 2 - 1 = 1$ in $\mathbb{F}_p$. Since $p \ge 3$, $2 \not\equiv 0, 1 \pmod p$; for $p \ge 5$, $1 < (p - 1)/2 < p$, so $(p - 1)/2 \notin \{0, 1\}$. For arbitrary $x, b_0 \in \mathbb{F}_p$, $b_1 = (x - b_0) \cdot 2^{-1}$ is the unique solution to $2 b_1 = x - b_0$, giving $p$ witnesses per $x$ and accepting all $x \in \mathbb{F}_p$.

## Depends on

- [Completeness, soundness, and determinism of ZK arithmetic circuits](circuit-completeness-soundness-determinism.md)
- [Soundness of the quadratic binary-check gadget over an integral domain](binary-check-gadget-soundness-over-prime-field.md)

## Proof depends on

- [Completeness, soundness, and determinism of ZK arithmetic circuits](circuit-completeness-soundness-determinism.md)
- [Soundness of the quadratic binary-check gadget over an integral domain](binary-check-gadget-soundness-over-prime-field.md)

## Sources

- S. Pailoor et al., "Automated Detection of Under-Constrained Circuits in Zero-Knowledge Proofs", *Proc. ACM Program. Lang.* 7 (PLDI), Article 168, 2023, Section 2 ([DOI 10.1145/3591282](https://doi.org/10.1145/3591282)).
- S. Chaliasos et al., "SoK: What Don't We Know? Understanding Security Vulnerabilities in SNARKs", *USENIX Security Symposium 2024*, Section 4.1 ([USENIX Security 2024](https://www.usenix.org/conference/usenixsecurity24/presentation/chaliasos)).
