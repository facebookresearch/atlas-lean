# Gröbner-basis cryptanalysis of arithmetization-oriented CICO systems

Encoding $\mathrm{CICO}_1$ for Poseidon, Rescue, or Anemoi as a sparse multivariate polynomial system over $\mathbb{F}_p$ with intermediate round variables yields a zero-dimensional ideal whose grevlex Gröbner basis and FGLM conversion govern algebraic security margins.

Let $\Pi : \mathbb{F}_p^t \to \mathbb{F}_p^t$ be an $R$-round arithmetization-oriented permutation (Poseidon, Rescue-Prime, or Anemoi) with S-box degree $\alpha$, and consider a $\mathrm{CICO}_1$ instance fixing the initial capacity and $t - 2$ input words so that one free input variable $x_0$ remains, with one constrained output coordinate $y_{\mathrm{out}} = b$.

**Theorem (Aly et al., 2020; Grassi et al., 2021; Bariant–Bouvier–Leurent–Perrin, 2022).**

1. **System formulation and round-skipping:** Introducing one auxiliary variable per active nonlinear S-box (using $y_i = x_i^\alpha$ for Poseidon, the folded degree-$\alpha$ round equations for Rescue, or the Closed Flystel equations for Anemoi) yields a sparse system $F$ of $n_{\mathrm{var}}$ degree-$\alpha$ polynomial equations in $n_{\mathrm{var}}$ variables over $\mathbb{F}_p$ whose solutions correspond bijectively to solutions of $\mathrm{CICO}_1$. Eliminating linear relations in the first round (or across partial rounds via linear subspaces in Poseidon) reduces $n_{\mathrm{var}}$ to the number of non-skipped S-boxes $N_S$.
2. **Complexity under Macaulay/regularity estimates:** When $F$ behaves as a regular sequence of $N_S$ degree-$\alpha$ equations in $N_S$ variables, the Macaulay bound gives $d_{\mathrm{reg}} \le 1 + N_S(\alpha - 1)$ and quotient dimension $D = \dim_{\mathbb{F}_p}(\mathbb{F}_p[x]/\langle F \rangle) \le \alpha^{N_S}$, so grevlex Gröbner-basis computation plus FGLM basis conversion to lexicographic order costs

$$
O\!\left(\binom{N_S + d_{\mathrm{reg}}}{d_{\mathrm{reg}}}^{\omega} + N_S D^3\right)
$$

operations in $\mathbb{F}_p$. However, because AO round systems are highly structured (triangular/chained across rounds), their actual solving degree can drop far below the Macaulay bound.

## Proof sketch

Each active S-box relation is bijective on $\mathbb{F}_p$ (since $\gcd(\alpha, p - 1) = 1$), so substituting intermediate S-box outputs into subsequent affine MDS layers defines a bijection between $\mathrm{CICO}_1$ solutions and the $\mathbb{F}_p$-variety of $F$. When the leading homogeneous parts of the $N_S$ degree-$\alpha$ equations form a regular sequence, Bézout's theorem bounds the quotient dimension by $D = \alpha^{N_S}$ and Macaulay's bound gives $d_{\mathrm{reg}} = 1 + N_S(\alpha - 1)$. Solving via grevlex $F_4/F_5$, FGLM conversion to lex order, and univariate Cantor–Zassenhaus root finding over $\mathbb{F}_p$ yields the stated complexity.

## Depends on

- [Constrained-Input Constrained-Output (CICO) problem for algebraic permutations](cico-problem-for-algebraic-permutations.md)
- [Hades design strategy and the Poseidon permutation](hades-and-poseidon-permutation.md)
- [Rescue and Rescue-Prime alternating forward-inverse permutations](rescue-and-rescue-prime-permutation.md)
- [Anemoi permutation, Flystel S-box, and Jive compression mode](anemoi-flystel-and-jive-construction.md)
- [Gröbner basis](../../../../RingTheory/ideals-and-constructions/gr-bner-bases/is-groebner-basis.md)
- [Buchberger's algorithm terminates with a Gröbner basis](../../../../RingTheory/ideals-and-constructions/gr-bner-bases/buchberger-algorithm-terminates.md)
- [Elimination Theorem](../../../../RingTheory/ideals-and-constructions/gr-bner-bases/elimination.md)

## Proof depends on

- [Constrained-Input Constrained-Output (CICO) problem for algebraic permutations](cico-problem-for-algebraic-permutations.md)
- [Gröbner basis](../../../../RingTheory/ideals-and-constructions/gr-bner-bases/is-groebner-basis.md)
- [Buchberger's algorithm terminates with a Gröbner basis](../../../../RingTheory/ideals-and-constructions/gr-bner-bases/buchberger-algorithm-terminates.md)
- [Elimination Theorem](../../../../RingTheory/ideals-and-constructions/gr-bner-bases/elimination.md)
- [Existence of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/linear-systems-and-gaussian-elimination/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Sources

- A. Aly, T. Ashur, E. Ben-Sasson, S. Dhooghe, and A. Szepieniec, "Design of Symmetric-Key Primitives for Advanced Cryptographic Protocols", *IACR Transactions on Symmetric Cryptology* 2020(3), 2020, Section 5 ([DOI 10.46586/tosc.v2020.i3.1-45](https://doi.org/10.46586/tosc.v2020.i3.1-45)).
- L. Grassi, D. Khovratovich, C. Rechberger, A. Roy, and M. Schofnegger, "Poseidon: A New Hash Function for Zero-Knowledge Proof Systems", *USENIX Security Symposium 2021*, Section 4 ([USENIX Security 2021](https://www.usenix.org/conference/usenixsecurity21/presentation/grassi)).
- A. Bariant, C. Bouvier, G. Leurent, and L. Perrin, "Algebraic Attacks against Some Arithmetization-Oriented Primitives", *IACR Transactions on Symmetric Cryptology* 2022(3), 2022, Sections 3–5 ([DOI 10.46586/tosc.v2022.i3.73-101](https://doi.org/10.46586/tosc.v2022.i3.73-101)).
- C. Bouvier et al., "New Design Techniques for Efficient Arithmetization-Oriented Hash Functions: Anemoi Permutations and Jive Compression Mode", *CRYPTO 2023*, LNCS 14083, Springer, 2023, Section 6 ([DOI 10.1007/978-3-031-38548-3_17](https://doi.org/10.1007/978-3-031-38548-3_17)).
