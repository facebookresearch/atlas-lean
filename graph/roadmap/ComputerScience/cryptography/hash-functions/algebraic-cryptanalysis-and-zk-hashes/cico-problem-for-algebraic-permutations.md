# Constrained-Input Constrained-Output (CICO) problem for algebraic permutations

Given a public arithmetic permutation $\Pi : \mathbb{F}_q^t \to \mathbb{F}_q^t$ and target constants $(a, b) \in \mathbb{F}_q^k \times \mathbb{F}_q^k$ ($1 \le k < t$), the $\mathrm{CICO}_k$ problem asks for a pair $(x, y) \in \mathbb{F}_q^{t-k} \times \mathbb{F}_q^{t-k}$ satisfying $\Pi(x, a) = (y, b)$.

Let $\mathbb{F}_q$ be a finite field (typically a large prime field $\mathbb{F}_p$ used inside zero-knowledge proof systems), let $t \ge 2$ be the sponge state width, and let $\Pi : \mathbb{F}_q^t \to \mathbb{F}_q^t$ be an unkeyed public permutation.

Fix an integer $1 \le k < t$ and target constants $a \in \mathbb{F}_q^k$ and $b \in \mathbb{F}_q^k$. The *$k$-Constrained-Input Constrained-Output problem* ($\mathrm{CICO}_k(\Pi, a, b)$) asks to find input and output completions $x, y \in \mathbb{F}_q^{t - k}$ such that

$$
\Pi(x_1, \dots, x_{t - k}, a_1, \dots, a_k) = (y_1, \dots, y_{t - k}, b_1, \dots, b_k) \qquad (\text{in } \mathbb{F}_q^t).
$$

Up to a fixed coordinate permutation matching the sponge layout (where the input fixes the $c$ capacity coordinates to $a = 0^c$ and the output constrains $k$ rate coordinates to the digest $b$), finding a single-block sponge preimage with digest length $k = c$ is an exact instance of $\mathrm{CICO}_k$. In algebraic cryptanalysis, $\mathrm{CICO}_1$ ($k = 1$, optionally with $t - 2$ additional input coordinates fixed to constants so one free input variable remains) is the standard benchmark polynomial system used to assess interpolation, Gröbner-basis, and resultant resistance of arithmetization-oriented permutations.

## Depends on

- [Sponge construction](../hash-constructions-and-idealized-models/sponge-construction.md)

## Proof depends on

None.

## Sources

- A. Aly, T. Ashur, E. Ben-Sasson, S. Dhooghe, and A. Szepieniec, "Design of Symmetric-Key Primitives for Advanced Cryptographic Protocols", *IACR Transactions on Symmetric Cryptology* 2020(3), 2020, Section 2 ([DOI 10.46586/tosc.v2020.i3.1-45](https://doi.org/10.46586/tosc.v2020.i3.1-45)).
- A. Bariant, C. Bouvier, G. Leurent, and L. Perrin, "Algebraic Attacks against Some Arithmetization-Oriented Primitives", *IACR Transactions on Symmetric Cryptology* 2022(3), 2022, Section 2 ([DOI 10.46586/tosc.v2022.i3.73-101](https://doi.org/10.46586/tosc.v2022.i3.73-101)).
