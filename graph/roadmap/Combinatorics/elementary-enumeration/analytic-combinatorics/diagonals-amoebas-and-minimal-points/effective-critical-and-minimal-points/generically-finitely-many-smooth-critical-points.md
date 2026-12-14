# A generic polynomial has finitely many smooth critical points

Fix the number of variables $d \ge 1$, a total degree $m \ge 1$ and a direction $r \in (0, \infty)^d$, and identify a polynomial of degree at most $m$ in $z_1, \ldots, z_d$ with its coefficient vector in $\mathbb{C}^N$, where $N = \binom{m + d}{d}$. There is a proper algebraic subset $C \subsetneq \mathbb{C}^N$, that is, the common zero set of a collection of polynomials that is not all of $\mathbb{C}^N$, such that every polynomial $Q$ of degree $m$ whose coefficient vector is not in $C$ has the following two properties.

1. The system $Q = \partial_{z_1} Q = \cdots = \partial_{z_d} Q = 0$ has no solution in $\mathbb{C}^d$: the complex affine zero set of $Q$ is smooth.
2. $Q$ has only finitely many [smooth critical points](../../smooth-multiple-and-cone-point-asymptotics/smooth-point-asymptotics/logarithmic-critical-equations.md) in the direction $r$ in $(\mathbb{C}^*)^d$.

## Depends on

- [Logarithmic equations for a smooth critical point](../../smooth-multiple-and-cone-point-asymptotics/smooth-point-asymptotics/logarithmic-critical-equations.md)

## Proof depends on

- [Generic smoothness of an affine hypersurface](../../../../../AlgebraicGeometry/varieties-and-projective-geometry/generic-properties-of-polynomials/generic-smoothness-of-an-affine-hypersurface.md)
- [Generic nondegeneracy of smooth critical points](generic-nondegeneracy-of-smooth-critical-points.md)
- [Finitely many nondegenerate smooth critical points](finitely-many-nondegenerate-smooth-critical-points.md)

## Proof outline

Following the source, take $C$ to be the union of the exceptional sets of generic smoothness and of generic nondegeneracy; a finite union of proper algebraic subsets of $\mathbb{C}^N$ is proper. Outside $C$, $Q$ has no singular zero, so it is square-free, and all its smooth critical points in the direction $r$ are nondegenerate, hence finite in number.

## Sources

- Stephen Melczer, *An Invitation to Analytic Combinatorics: From One to Several Variables*, Texts & Monographs in Symbolic Computation, Springer, 2021; read in the author's submitted manuscript (2020), with that manuscript's numbering and page numbers: §5.3.4, Definition 5.11, Proposition 5.11 and its proof, pp. 236–242. The source states Proposition 5.11 for rational functions $G/H$ and directions in $(\mathbb{R} \setminus \{0\})^d$; its proof treats smoothness and the critical points as properties of the denominator alone, and the statement here is that form, for a positive direction. <https://melczer.ca/files/Melczer-SubmittedManuscript.pdf>
- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024; read in the authors' PDF, whose page numbers are those of the printed book: §7.2, Remark 7.9 following the smooth equations (7.8), printed p. 200; §8.2.1, Remark 8.7, printed p. 243. Both remarks state the result informally and cite the algebraic Sard theorem. <https://acsvproject.com/PemantleWilsonMelczer23.pdf>
