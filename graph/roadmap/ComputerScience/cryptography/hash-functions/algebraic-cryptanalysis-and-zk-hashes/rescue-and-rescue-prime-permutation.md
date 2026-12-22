# Rescue and Rescue-Prime alternating forward-inverse permutations

Rescue and Rescue-Prime iterate $N$ rounds over $\mathbb{F}_p^t$ that alternate the low-degree S-box $x \mapsto x^\alpha$ and its high-degree inverse $x \mapsto x^{1/\alpha}$ separated by an MDS matrix, achieving high forward and backward degree while remaining degree-$\alpha$ verifiable in ZK circuits.

Let $\mathbb{F}_p$ be a prime field, $t \ge 2$ the state width, and $\alpha \ge 3$ the smallest integer with $\gcd(\alpha, p - 1) = 1$. Let $\alpha^{-1} \in \{1, \dots, p - 2\}$ be the multiplicative inverse of $\alpha$ modulo $p - 1$, so that $(x^\alpha)^{\alpha^{-1}} = x$ for all $x \in \mathbb{F}_p$, while $\alpha^{-1} = \Theta(p)$ has very large algebraic degree as a univariate polynomial. Let $M \in \mathbb{F}_p^{t \times t}$ be an MDS matrix and $c^{(r, 1)}, c^{(r, 2)} \in \mathbb{F}_p^t$ round constants.

Each round $r = 1, \dots, N$ of the *Rescue-Prime permutation* $\Pi_{\mathrm{Rescue}} : \mathbb{F}_p^t \to \mathbb{F}_p^t$ (Szepieniec–Ashur–Dhooghe, 2020, simplifying the Rescue family of Aly et al., 2020) executes two half-rounds:

1. **Forward half-round:** Apply the low-degree S-box $x_j \mapsto x_j^\alpha$ componentwise, multiply by $M$, and add $c^{(r, 1)}$.
2. **Inverse half-round:** Apply the high-degree inverse S-box $x_j \mapsto x_j^{\alpha^{-1}}$ componentwise, multiply by $M$, and add $c^{(r, 2)}$.

**Low-degree verification folding:** Because $y = x^{\alpha^{-1}} \iff y^\alpha = x$ in $\mathbb{F}_p$, a single round mapping input $x$ to output $z$ with intermediate state $u = M(x^\alpha) + c^{(r, 1)}$ satisfies the degree-$\alpha$ algebraic verification equations

$$
\bigl(M^{-1}(z - c^{(r, 2)})\bigr)_j^{\alpha} = \bigl(M(x^\alpha) + c^{(r, 1)}\bigr)_j \qquad (1 \le j \le t),
$$

which avoids representing $x^{\alpha^{-1}}$ in R1CS/AIR constraints while forcing both forward and backward univariate interpolation degrees to reach $\Omega(p)$ after just one round.

## Depends on

- [Structural properties of SPNs and Feistel networks](../../symmetric-key/block-cipher-constructions/spn-and-feistel-structure.md)

## Proof depends on

None.

## Sources

- A. Aly, T. Ashur, E. Ben-Sasson, S. Dhooghe, and A. Szepieniec, "Design of Symmetric-Key Primitives for Advanced Cryptographic Protocols", *IACR Transactions on Symmetric Cryptology* 2020(3), 2020, Sections 4.1 and 6 (Rescue family) ([DOI 10.46586/tosc.v2020.i3.1-45](https://doi.org/10.46586/tosc.v2020.i3.1-45)).
- A. Szepieniec, T. Ashur, and S. Dhooghe, "Rescue-Prime: a Standard Specification (SoK)", IACR ePrint 2020/1143 (Version 2020-09-22, fixed specification), Section 2 ([IACR ePrint 2020/1143](https://eprint.iacr.org/2020/1143)).
