# Parallel composition of pseudorandom generators

Let $G$ be a pseudorandom generator defined over $(S, R)$ and let $n \ge 1$ be polynomially bounded in the security parameter. The *$n$-wise parallel composition* $G'$ is the generator defined over $(S^n, R^n)$ by $G'(s_1, \dots, s_n) = (G(s_1), \dots, G(s_n))$.

**Theorem.** If $G$ is a secure PRG, then $G'$ is a secure PRG. In particular, for every PRG adversary $A$ attacking $G'$ there is a PRG adversary $B$ attacking $G$, an elementary wrapper around $A$, such that

$$\mathrm{PRGadv}[A, G'] = n \cdot \mathrm{PRGadv}[B, G],$$

where the advantage of an adversary against a generator is the absolute difference between the probabilities that it outputs $1$ on an output of the generator for a uniformly random seed and on a uniformly random element of the output space.

## Depends on

- [PRG advantage](prg-advantage.md)

## Proof depends on

- [The hybrid step](../../security-games/games-and-advantages/advantage-hybrid-uniform.md)

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023, <https://toc.cryptobook.us/>, Section 3.4.1 and Theorem 3.2, with Attack Game 3.1.
