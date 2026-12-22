# Overdefined quadratic S-box relations and the XSL equation system

An algebraic block-cipher representation expresses each round S-box $y = S(x)$ as a system of linearly independent quadratic equations over $\mathbb{F}_2$ (such as the $39$ probability-$1$ quadratic relations of the AES inversion S-box), producing a sparse overdefined quadratic system for key recovery.

Let $S : \mathbb{F}_2^s \to \mathbb{F}_2^s$ be a bijective block-cipher S-box (such as the $8$-bit AES S-box $x \mapsto A(y) \oplus c$ over $\mathbb{F}_{2^8}$, where $y = S_{\mathrm{inv}}(x) = x^{254}$ satisfies $x \cdot y = 1$ for $x \neq 0$ and $y = 0$ for $x = 0$).

1. **Quadratic S-box relations:** The space of quadratic (degree $\le 2$) Boolean equations over $\mathbb{F}_2$ satisfied with probability $1$ by all $2^s$ graph points $(x, S(x)) \in \mathbb{F}_2^{2s}$ has dimension $r$ determined by the rank deficit of the evaluation matrix of all $1 + 2s + \binom{2s}{2}$ monomials on the graph. For the AES inversion map $y = x^{254}$ on $\mathbb{F}_{2^8}$ ($s = 8$), Courtois and Pieprzyk (2002) exhibit **$23$ bi-affine equations** ($7$ from the non-constant-term coordinates of $x y = 1$, plus $16$ from $x^2 y = x$ and $x y^2 = y$) together with **$16$ fully quadratic equations** (from $x^4 y = x^3$ and $x y^4 = y^3$), totaling **$r = 39$ linearly independent quadratic equations** in $16$ bits that hold with probability $1$ (whereas the 24th bi-affine equation from the constant coordinate of $x y = 1$ fails at $x = y = 0$ and holds only with probability $255/256$).
2. **Whole-cipher overdefined system and XSL:** Introducing intermediate round state bits and key bits for an $R$-round SPN cipher yields a sparse quadratic system over $\mathbb{F}_2$ (in Courtois–Pieprzyk, Appendix A, the AES-128 system has $8000$ quadratic equations in $1600$ variables using $40$ equations per S-box across $200$ S-box evaluations). The *eXtended Sparse Linearization (XSL)* heuristic multiplies equations selectively by products of monomials from other S-boxes to exploit block sparsity; Cid and Leurent (2005) show that XSL, as Courtois and Pieprzyk describe it, cannot solve the AES system, because after an initial substitution it makes no further use of the S-box equations, and that the natural repair amounts to XL on a larger system, with an estimated complexity of at least about $2^{492}$ for AES-128.

## Depends on

- [Algebraic normal form and algebraic degree of a Boolean function](algebraic-normal-form-and-degree-of-boolean-functions.md)
- [Structural properties of SPNs and Feistel networks](../../symmetric-key/block-cipher-constructions/spn-and-feistel-structure.md)

## Proof depends on

None.

## Sources

- N. T. Courtois and J. Pieprzyk, "Cryptanalysis of Block Ciphers with Overdefined Systems of Equations", *ASIACRYPT 2002*, LNCS 2501, Springer, 2002, Sections 2–6 and Appendix A ([DOI 10.1007/3-540-36178-2_17](https://doi.org/10.1007/3-540-36178-2_17)).
- C. Cid and G. Leurent, "An Analysis of the XSL Algorithm", *ASIACRYPT 2005*, LNCS 3788, Springer, 2005, Sections 3–5 and 7 ([DOI 10.1007/11593447_18](https://doi.org/10.1007/11593447_18)).
- C. Carlet, *Boolean Functions for Cryptography and Coding Theory*, Cambridge University Press, 2021, Section 11.3 ([DOI 10.1017/9781108606806](https://doi.org/10.1017/9781108606806)).
