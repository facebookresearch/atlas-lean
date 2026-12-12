# Efficient quantum algorithm for the abelian hidden subgroup problem

For every finite abelian group given by generators of known order, a hidden subgroup can be found by a quantum algorithm using a polynomial number of oracle queries and polynomial time in the logarithm of the group order, generalizing Simon's, Shor's and the discrete-logarithm algorithms.

**Theorem (Kitaev 1995; Mosca–Ekert 1998).** Let $G = \mathbb{Z}_{N_1} \times \cdots \times \mathbb{Z}_{N_k}$ be a finite abelian group with the orders $N_1, \dots, N_k \ge 2$ given, and let $f : G \to S$ be given by a quantum oracle $|g\rangle|y\rangle \mapsto |g\rangle|y \oplus f(g)\rangle$ such that, for an unknown subgroup $H \le G$, $f(g) = f(g')$ if and only if $g - g' \in H$. There is a quantum algorithm that, with probability at least $2/3$, outputs a generating set of $H$, using a number of oracle queries and an amount of additional time polynomial in $\log |G|$.

## Expansion

Each round prepares the uniform superposition over $G$, queries $f$, discards the output register to obtain a uniform superposition over a random coset $g + H$, and applies the Fourier transform of $G$ (a product of transforms over the cyclic factors, approximated by phase estimation when $N_i$ is not a power of two). Measurement yields a uniformly random character $\chi$ in the annihilator $H^{\perp}$. After $O(\log |G|)$ rounds the sampled characters generate $H^{\perp}$ with probability at least $2/3$, and $H = (H^{\perp})^{\perp}$ is computed classically by solving linear systems over $\mathbb{Z}$ (Smith normal form).

Key unstated prerequisites needed before this node is ready for formalization:

- Characters of finite abelian groups, annihilators and the duality $(H^{\perp})^{\perp} = H$.
- The quantum Fourier transform over $\mathbb{Z}_N$ for arbitrary $N$, via phase estimation.
- The bound that $O(\log |G|)$ uniform samples generate a subgroup with constant probability.

## Depends on

- [Simon's algorithm](../../simon-s-algorithm.md)
- [Quantum phase estimation](../../quantum-phase-estimation.md)

## Proof depends on

- [Simon's algorithm](../../simon-s-algorithm.md)
- [Quantum phase estimation](../../quantum-phase-estimation.md)

## Sources

- M. Mosca and A. Ekert, “The Hidden Subgroup Problem and Eigenvalue Estimation on a Quantum Computer”, *Quantum Computing and Quantum Communications (QCQC 1998), Lecture Notes in Computer Science* 1509 (1999), 174–188, [doi:10.1007/3-540-49208-9_15](https://doi.org/10.1007/3-540-49208-9_15) (main theorem and its proof via eigenvalue estimation, Sections 3 and 4).
