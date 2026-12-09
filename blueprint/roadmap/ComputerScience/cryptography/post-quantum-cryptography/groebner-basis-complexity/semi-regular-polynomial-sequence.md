# Semi-regular polynomial sequence

We define a semi-regular sequence of overdetermined homogeneous polynomials $(f_1, \dots, f_m)$ ($m > n$) as one whose multiplication maps by $f_i$ modulo $\langle f_1, \dots, f_{i-1} \rangle$ remain injective in every degree strictly below the ideal's degree of regularity.

Let $k$ be a field, $n \ge 1$, and $R = k[x_1, \dots, x_n]$ with the standard grading. For a homogeneous ideal $I \subseteq R$ whose quotient $R/I$ is Artinian (so $(R/I)_d = 0$ for all sufficiently large $d$), we define the *degree of regularity* of $I$ as

$$
d_{\mathrm{reg}}(I) = \min \{ d \ge 0 : (R/I)_d = 0 \}.
$$

1. **Field semi-regularity (Bardet, 2004; Bardet–Faugère–Salvy–Yang, 2005):** A sequence of homogeneous polynomials $f_1, \dots, f_m \in R$ of positive degrees $d_1, \dots, d_m$ generating an ideal $I$ with $d_{\mathrm{reg}}(I) < \infty$ is called *semi-regular* if for every $1 \le i \le m$ and every homogeneous $g \in R$ with $\deg(g) + d_i < d_{\mathrm{reg}}(I)$, the membership $g f_i \in \langle f_1, \dots, f_{i-1} \rangle$ occurs only when $g \in \langle f_1, \dots, f_{i-1} \rangle$. That is, no nontrivial syzygies arise below $d_{\mathrm{reg}}(I)$.
2. **Boolean ($\mathbb{F}_2$) semi-regularity (Bardet–Faugère–Salvy–Spaenlehauer, 2013):** In the graded quotient ring $B = \mathbb{F}_2[x_1, \dots, x_n] / \langle x_1^2, \dots, x_n^2 \rangle$ (the homogeneous top-degree part of the Boolean field equations $x_j^2 - x_j$), a homogeneous sequence $f_1, \dots, f_m \in B$ of degrees $d_i \ge 1$ is called *semi-regular over $\mathbb{F}_2$* if for each $i$ and every homogeneous $g \in B$ with $\deg(g) + d_i < d_{\mathrm{reg}}(I)$, the membership $g f_i \in \langle f_1, \dots, f_{i-1} \rangle$ occurs only when $g \in \langle f_1, \dots, f_{i-1}, f_i \rangle$ (accounting for the trivial Frobenius syzygy $f_i^2 = 0$ in $B$).

## Depends on

- [Regular sequence on a module](../../../../RingTheory/local-rings/regular-sequence.md)
- [Hilbert Function](../../../../RingTheory/not-yet-classified/projective-hilbert-growth/hilbert-function.md)
- [Boolean Ideal](../../../../Algebra/polynomials/multilinearization-of-multivariate-polynomials/boolean-ideal.md)

## Proof depends on

None.

## Sources

- M. Bardet, *Étude des systèmes algébriques surdéterminés. Applications aux codes correcteurs et à la cryptographie*, PhD thesis, Université Paris 6, 2004, Chapter 3.
- M. Bardet, J.-C. Faugère, B. Salvy, and B.-Y. Yang, "Asymptotic Behaviour of the Degree of Regularity of Semi-Regular Polynomial Systems", *MEGA 2005*, Section 2 ([MEGA 2005 PDF](https://homepage.iis.sinica.edu.tw/papers/byyang/2396-F.pdf)).
- M. Bardet, J.-C. Faugère, B. Salvy, and P.-J. Spaenlehauer, "On the complexity of solving quadratic Boolean systems", *Journal of Complexity* 29(1), 2013, Definition 5 ([DOI 10.1016/j.jco.2012.07.001](https://doi.org/10.1016/j.jco.2012.07.001)).
