# Sequential composition of pseudorandom generators

Let $G$ be a pseudorandom generator defined over $(S, R \times S)$, for finite sets $S$ and $R$, and let $n \ge 1$ be polynomially bounded in the security parameter. The *$n$-wise sequential (Blum–Micali) composition* $G'$ is the generator defined over $(S, R^n \times S)$ that on a seed $s_0 = s$ computes $(r_1, s_1) = G(s_0)$, $(r_2, s_2) = G(s_1)$, and so on up to $(r_n, s_n) = G(s_{n-1})$, and outputs $(r_1, \dots, r_n, s_n)$.

**Theorem.** If $G$ is a secure PRG, then $G'$ is a secure PRG. In particular, for every PRG adversary $A$ attacking $G'$ there is a PRG adversary $B$ attacking $G$, an elementary wrapper around $A$, such that

$$\mathrm{PRGadv}[A, G'] = n \cdot \mathrm{PRGadv}[B, G],$$

where the advantage of an adversary against a generator is the absolute difference between the probabilities that it outputs $1$ on an output of the generator for a uniformly random seed and on a uniformly random element of the output space.

## Depends on

- [PRG advantage](prg-advantage.md)

## Proof depends on

- [The hybrid step](../../security-games/games-and-advantages/advantage-hybrid-uniform.md)

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023, <https://toc.cryptobook.us/>, Section 3.4.2 and Theorem 3.3, with Attack Game 3.1.
