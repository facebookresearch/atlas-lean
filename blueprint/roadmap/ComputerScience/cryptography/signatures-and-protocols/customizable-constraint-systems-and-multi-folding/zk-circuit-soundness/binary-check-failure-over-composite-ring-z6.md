# Failure of the quadratic binary-check gadget over the composite ring Z/6Z

Dropping the integral-domain hypothesis makes the binary-check constraint $x(x - 1) = 0$ unsound: over $R = \mathbb{Z}/6\mathbb{Z}$, the equation admits exactly four roots $\{0, 1, 3, 4\}$, exhibiting two non-binary witnesses $x = 3$ and $x = 4$.

Let $R = \mathbb{Z}/6\mathbb{Z}$ be the commutative ring of integers modulo $6$, which is **not** an integral domain because $2 \cdot 3 \equiv 0 \pmod 6$. Consider the quadratic constraint $x(x - 1) = 0$ in $R$.

**Theorem.** The solution set of $x(x - 1) \equiv 0 \pmod 6$ in $\mathbb{Z}/6\mathbb{Z}$ is exactly $\{0, 1, 3, 4\}$:

$$
3 \cdot (3 - 1) = 3 \cdot 2 = 6 \equiv 0 \pmod 6, \qquad 4 \cdot (4 - 1) = 4 \cdot 3 = 12 \equiv 0 \pmod 6,
$$

while $2 \cdot 1 = 2 \not\equiv 0$ and $5 \cdot 4 = 20 \equiv 2 \not\equiv 0 \pmod 6$. More generally, over $\mathbb{Z}/N\mathbb{Z}$ where $N = p_1^{e_1} \cdots p_r^{e_r}$ has $r \ge 2$ distinct prime factors, the Chinese Remainder Theorem $\mathbb{Z}/N\mathbb{Z} \cong \prod_{j=1}^r \mathbb{Z}/p_j^{e_j}\mathbb{Z}$ produces exactly $2^r > 2$ idempotent roots of $x(x - 1) = 0$, breaking soundness of the binary-check gadget over every non-prime-power composite modulus $N$.

## Depends on

- [Soundness of the quadratic binary-check gadget over an integral domain](binary-check-gadget-soundness-over-prime-field.md)
- [Completeness, soundness, and determinism of ZK arithmetic circuits](circuit-completeness-soundness-determinism.md)

## Proof depends on

- [Soundness of the quadratic binary-check gadget over an integral domain](binary-check-gadget-soundness-over-prime-field.md)
- [Completeness, soundness, and determinism of ZK arithmetic circuits](circuit-completeness-soundness-determinism.md)

## Sources

- D. S. Dummit and R. M. Foote, *Abstract Algebra*, 3rd ed., John Wiley & Sons, 2004, Section 7.6 (Chinese Remainder Theorem and idempotents in $\mathbb{Z}/n\mathbb{Z}$).
- A. Ozdemir, G. Kremer, C. Tinelli, and C. Barrett, "Satisfiability Modulo Finite Fields", *CAV 2023*, LNCS 13965, Springer, 2023, Section 2 ([DOI 10.1007/978-3-031-37703-7_8](https://doi.org/10.1007/978-3-031-37703-7_8)).
