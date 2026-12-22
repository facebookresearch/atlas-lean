# Free-lunch Gröbner bases and univariate elimination attacks on AO permutations

Choosing a weighted monomial order matching round-by-round variable degrees can make the leading monomials of an AO CICO system pairwise coprime, giving a Gröbner basis at zero computation cost and leaving the search for a univariate polynomial of the ideal and for its roots.

Let $F = (f_1, \dots, f_n) \subset \mathbb{F}_p[x_1, \dots, x_n]$ be a zero-dimensional polynomial system encoding a $\mathrm{CICO}_1$ instance of an arithmetization-oriented permutation.

**Theorem (Bariant–Boeuf–Lemoine–Manterola Ayala–Øygarden–Perrin–Raddum, 2024).**

1. **Free-lunch Gröbner basis via Buchberger's product criterion:** Suppose there exists a weighted monomial order $\prec_w$ on $\mathbb{F}_p[x_1, \dots, x_n]$ under which the leading monomials $\mathrm{LM}_{\prec_w}(f_1), \dots, \mathrm{LM}_{\prec_w}(f_n)$ are **pairwise coprime** (in particular, $\mathrm{LM}_{\prec_w}(f_i) = x_i^{e_i}$ for positive integers $e_1, \dots, e_n$). Then $F$ is **already** a $\prec_w$-Gröbner basis of $\langle F \rangle$ with quotient dimension $D = \prod_{i=1}^n e_i$, requiring **zero** Macaulay matrix reductions to obtain the initial Gröbner basis.
2. **Application to AO primitives (Griffin, Arion, Anemoi):** For the CICO modelings of Griffin and Arion with $x_1$ the unknown input and one further variable for each inverse power map, a weighted order makes every leading monomial a pure power $x_i^{e_i}$ provided the polynomial of the constrained output contains the monomial $x_1^{d}$, where $d$ is the product of the degrees of the polynomial maps that model the rounds; the source assumes this condition for both designs. For Anemoi on $\mathbb{F}_p^2$ with $p$ an odd prime, the polynomial of the constrained output has, for every monomial order, a leading monomial that is not a power of $x_1$ alone; the source replaces it by a combination with the round polynomials and proves that the resulting system is a FreeLunch system whose zeros include every solution of the CICO instance. In these cases no $F_4/F_5$ Gröbner-basis step is needed. FGLM then converts the basis to a lexicographic one in $O(n D^3)$ operations, and when the matrix of multiplication by $x_1$ on the quotient $\mathbb{F}_p[x_1, \dots, x_n]/\langle F \rangle$ is known, the source's own algorithm finds a solution for $x_1$ in time $\tilde O\bigl(e_1 (e_2 \cdots e_n)^{\omega}\bigr)$, where $2 \le \omega \le 3$ is the exponent of linear algebra, the last step being univariate root extraction via $\gcd(g(X), X^p - X)$ (complementing the round-skipping and univariate root-finding attacks of Bariant–Bouvier–Leurent–Perrin, 2022 on Poseidon and Rescue). The source gives no bound for computing that matrix other than the one of FGLM.

## Proof sketch

By Buchberger's first (product) criterion, whenever two polynomials $f_i, f_j$ have coprime leading monomials $\gcd(\mathrm{LM}_{\prec_w}(f_i), \mathrm{LM}_{\prec_w}(f_j)) = 1$, their S-polynomial $S(f_i, f_j)$ reduces to $0$ modulo $\{f_i, f_j\}$ via the Koszul syzygy $f_j \cdot f_i - f_i \cdot f_j = 0$. Therefore, when all $\binom{n}{2}$ pairs $(f_i, f_j)$ have pairwise coprime leading monomials $\mathrm{LM}_{\prec_w}(f_i) = x_i^{e_i}$, Buchberger's criterion is satisfied identically without computing any new basis elements. The standard monomials not divisible by any $x_i^{e_i}$ are exactly $\{\prod_{i=1}^n x_i^{a_i} : 0 \le a_i < e_i\}$, whose count is $D = \prod_{i=1}^n e_i$.

## Depends on

- [Gröbner-basis cryptanalysis of arithmetization-oriented CICO systems](groebner-basis-attack-on-ao-cico-systems.md)
- [Gröbner basis](../../../../RingTheory/ideals-and-constructions/gr-bner-bases/is-groebner-basis.md)
- [Elimination Theorem](../../../../RingTheory/ideals-and-constructions/gr-bner-bases/elimination.md)
- [Monomial order](../../../../RingTheory/ideals-and-constructions/gr-bner-bases/monomial-order.md)
- [FGLM basis-conversion algorithm and complexity](../../post-quantum-cryptography/groebner-basis-complexity/fglm-basis-conversion-complexity.md)

## Proof depends on

- [Gröbner-basis cryptanalysis of arithmetization-oriented CICO systems](groebner-basis-attack-on-ao-cico-systems.md)
- [Gröbner basis](../../../../RingTheory/ideals-and-constructions/gr-bner-bases/is-groebner-basis.md)
- [Buchberger's algorithm terminates with a Gröbner basis](../../../../RingTheory/ideals-and-constructions/gr-bner-bases/buchberger-algorithm-terminates.md)
- [Elimination Theorem](../../../../RingTheory/ideals-and-constructions/gr-bner-bases/elimination.md)

## Sources

- A. Bariant, A. Boeuf, A. Lemoine, I. Manterola Ayala, M. Øygarden, L. Perrin, and H. Raddum, "The Algebraic FreeLunch: Efficient Gröbner Basis Attacks Against Arithmetization-Oriented Primitives", *CRYPTO 2024*, LNCS 14923, Springer, 2024, Sections 2–5: Proposition 1 (Section 2.2), Definition 8, Proposition 4 and Theorem 1 (Section 3.1), Section 3.2 (change of order), Proposition 6 (Section 3.4), Section 3.5, Sections 4.1 and 4.2 (Griffin and Arion) and Section 5 with Proposition 7 (Anemoi) ([DOI 10.1007/978-3-031-68385-5_5](https://doi.org/10.1007/978-3-031-68385-5_5)).
- A. Bariant, C. Bouvier, G. Leurent, and L. Perrin, "Algebraic Attacks against Some Arithmetization-Oriented Primitives", *IACR Transactions on Symmetric Cryptology* 2022(3), 2022, Sections 3–4 (round-skipping and univariate root finding) ([DOI 10.46586/tosc.v2022.i3.73-101](https://doi.org/10.46586/tosc.v2022.i3.73-101)).
- D. A. Cox, J. Little, and D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., Springer, 2015, Chapter 2, Section 9, Proposition 4 (Buchberger's coprime leading-monomial criterion) ([DOI 10.1007/978-3-319-16721-3](https://doi.org/10.1007/978-3-319-16721-3)).
