# Soundness of the bounded LessThan comparison gadget over a prime field

For integers $a, b \in [0, 2^k)$ encoded in a prime field $\mathbb{F}_p$ with $2^{k+1} < p$, decomposing $a - b + 2^k = \sum_{i=0}^k 2^i c_i$ into $k + 1$ constrained bits soundly computes $\mathbf{1}_{a < b} = 1 - c_k$, whereas violating $a, b < 2^k$ or $2^{k+1} < p$ allows wraparound forgery.

Let $p$ be a prime and $k \ge 1$ an integer. Consider the `LessThan(k)` gadget on inputs $a, b \in \mathbb{F}_p$, witness bits $(c_0, \dots, c_k) \in \mathbb{F}_p^{k+1}$, and output $\mathrm{out} \in \mathbb{F}_p$:

$$
c_i(c_i - 1) = 0 \quad (0 \le i \le k), \qquad a - b + 2^k = \sum_{i=0}^k 2^i c_i \quad (\text{in } \mathbb{F}_p), \qquad \mathrm{out} = 1 - c_k.
$$

**Theorem.**

1. **Completeness and soundness under input range bounds and $2^{k+1} < p$:** Whenever $a, b \in \{0, \dots, 2^k - 1\}$ and $2^{k+1} < p$, the integer $v = a - b + 2^k$ satisfies $1 \le v \le 2^{k+1} - 1 < p$, so the modular equation lifts faithfully to $\mathbb{Z}$ with no wraparound. Moreover, $v < 2^k$ (meaning $c_k = 0$ and $\mathrm{out} = 1$) holds if and only if $a < b$, and $2^k \le v < 2^{k+1}$ (meaning $c_k = 1$ and $\mathrm{out} = 0$) holds if and only if $a \ge b$.
2. **Forgery without input range checks:** If $a, b$ are **not** independently range-checked to $[0, 2^k)$ (even with $2^{k+1} < p$), choosing $a = p - 1$ and $b = 0$ gives $a - b + 2^k \equiv 2^k - 1 \pmod p$, whose $(k+1)$-bit expansion has $c_k = 0$, outputting $\mathrm{out} = 1$ and falsely certifying $p - 1 < 0$.
3. **Forgery when $2^k < p < 2^{k+1}$:** Even when $a, b \in [0, 2^k)$ are range-checked, violating $2^{k+1} < p$ allows wraparound forgery: taking $a = p - 2^k \in \{1, \dots, 2^k - 1\}$ and $b = 0$ yields $a - b + 2^k = p \equiv 0 \pmod p$, satisfied by $(c_0, \dots, c_k) = (0, \dots, 0)$ with $\mathrm{out} = 1$, falsely certifying $a < 0$.

## Proof sketch

Since $0 \le a \le 2^k - 1$ and $0 \le b \le 2^k - 1$, the integer $v = a - b + 2^k$ lies in $[1, 2^{k+1} - 1]$. When $2^{k+1} < p$, the $k + 1$ bit constraints $c_i(c_i - 1) = 0$ ensure $\sum_{i=0}^k 2^i c_i \in [0, 2^{k+1} - 1] \subset [0, p - 1]$, so equality in $\mathbb{F}_p$ lifts to $\mathbb{Z}$. Uniqueness of $(k+1)$-bit expansion gives $c_k = 0 \iff v < 2^k \iff a < b$, hence $\mathrm{out} = 1 - c_k = \mathbf{1}_{a < b}$. For (2), $a = p - 1, b = 0$ gives $(p - 1) - 0 + 2^k \equiv 2^k - 1 \pmod p$, solved by $c_0 = \dots = c_{k-1} = 1, c_k = 0$ and $\mathrm{out} = 1$. For (3), if $2^k < p < 2^{k+1}$ then $1 \le p - 2^k < 2^k$, so $a = p - 2^k, b = 0$ are valid in $[0, 2^k)$ yet $a - b + 2^k = p \equiv 0 \pmod p$, solved by $c_0 = \dots = c_k = 0$ and $\mathrm{out} = 1$.

## Depends on

- [Soundness and completeness of the k-bit decomposition range-check gadget](soundness-of-bit-decomposition-range-check.md)
- [Completeness, soundness, and determinism of ZK arithmetic circuits](circuit-completeness-soundness-determinism.md)

## Proof depends on

- [Soundness and completeness of the k-bit decomposition range-check gadget](soundness-of-bit-decomposition-range-check.md)
- [Soundness of the quadratic binary-check gadget over an integral domain](binary-check-gadget-soundness-over-prime-field.md)

## Sources

- A. Kosba, C. Papamanthou, and E. Shi, "xJsnark: A Framework for Efficient Verifiable Computation", *2018 IEEE Symposium on Security and Privacy (S&P)*, IEEE, 2018, Section IV ([DOI 10.1109/SP.2018.00018](https://doi.org/10.1109/SP.2018.00018)).
- S. Pailoor et al., "Automated Detection of Under-Constrained Circuits in Zero-Knowledge Proofs", *Proc. ACM Program. Lang.* 7 (PLDI), Article 168, 2023, Section 5.2 ([DOI 10.1145/3591282](https://doi.org/10.1145/3591282)).
