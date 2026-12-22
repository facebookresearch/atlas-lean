# Generic smoothness of an affine hypersurface

Fix $d \ge 1$ and $\delta \ge 1$, and identify a polynomial $H = \sum_{|i|_1 \le \delta} c_i z^i \in \mathbb{C}[z_1, \ldots, z_d]$ of degree at most $\delta$ with its coefficient vector $(c_i) \in \mathbb{C}^{m_\delta}$, where $m_\delta = \binom{\delta + d}{d}$ is the number of monomials of degree at most $\delta$. There is a proper algebraic subset $C_\delta \subsetneq \mathbb{C}^{m_\delta}$, that is, the common zero set of a collection of polynomials that is not all of $\mathbb{C}^{m_\delta}$, such that, for every polynomial $H$ of degree $\delta$ whose coefficient vector is not in $C_\delta$, the system

$$
H(z) = \partial_{z_1} H(z) = \cdots = \partial_{z_d} H(z) = 0
$$

has no solution $z \in \mathbb{C}^d$.

## Depends on

None.

## Proof depends on

- [A genericity criterion by homogenization](genericity-criterion-by-homogenization.md)

## Proof outline

Apply the criterion with the coefficients of $H$ as the variables $c$. For the polynomial $1 - z_1^\delta - \cdots - z_d^\delta$ the homogenized system is $z_0^\delta - z_1^\delta - \cdots - z_d^\delta = -\delta z_1^{\delta-1} = \cdots = -\delta z_d^{\delta-1} = 0$, which has no solution in $\mathbb{P}^d$.

## Sources

- Stephen Melczer, *An Invitation to Analytic Combinatorics: From One to Several Variables*, Texts & Monographs in Symbolic Computation, Springer, 2021; read in the author's submitted manuscript (2020), with that manuscript's numbering and page numbers: §5.3.4, Definitions 5.10 and 5.11 and Lemma 5.9 with its proof, pp. 236 and 239–240. <https://melczer.ca/files/Melczer-SubmittedManuscript.pdf>
- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024; read in the authors' PDF, whose page numbers are those of the printed book: §8.2.1, Remark 8.7, printed p. 243, which states the result informally and cites the algebraic Sard theorem. <https://acsvproject.com/PemantleWilsonMelczer23.pdf>
