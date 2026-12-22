# Projection along projective space preserves algebraic sets

Let $n, m \ge 0$. A subset of $\mathbb{C}^m$ is algebraic if it is the common zero set of a collection of complex polynomials, and a subset of $\mathbb{P}^m$ is algebraic if it is the common zero set of a collection of homogeneous complex polynomials in $m+1$ variables. A subset of $\mathbb{P}^n \times \mathbb{C}^m$ is algebraic if it is the common zero set of a collection of complex polynomials $f(x_0, \ldots, x_n, y_1, \ldots, y_m)$, each homogeneous in the variables $x$, and a subset of $\mathbb{P}^n \times \mathbb{P}^m$ is algebraic if it is the common zero set of a collection of complex polynomials $f(x_0, \ldots, x_n, y_0, \ldots, y_m)$, each homogeneous in $x$ and in $y$ separately. Let $A$ be $\mathbb{C}^m$ or $\mathbb{P}^m$, and let $\pi : \mathbb{P}^n \times A \to A$ be the projection. Then $\pi(V)$ is an algebraic set in $A$ for every algebraic set $V$ in $\mathbb{P}^n \times A$.

## Expansion

This page becomes ready once the proof prerequisite below has a page, linked under `## Proof depends on`.

- Proof prerequisite: the projective Nullstellensatz in the form the source's proof uses: homogeneous polynomials $f_1, \ldots, f_r \in \mathbb{C}[x_0, \ldots, x_n]$ have a common zero in $\mathbb{P}^n$ if and only if, for every $k$, some monomial of degree $k$ is not a $\mathbb{C}[x]$-linear combination of $f_1, \ldots, f_r$. The source cites Mumford, *Algebraic Geometry I: Complex Projective Varieties*, Corollary 2.3, and Cox, Little and O'Shea, *Ideals, Varieties, and Algorithms*, Chapter 8, §3.

## Depends on

- [Projective space](../../degrees-intersections-and-resultants/b-zout-s-theorem/proj-space.md)

## Proof depends on

None.

## Proof outline

The source follows Mumford's Theorem 2.23. For $A = \mathbb{C}^m$, let $V$ be cut out by $f_1, \ldots, f_r$. For fixed $Y \in \mathbb{C}^m$ and each $k$, the condition that some monomial of degree $k$ is not a $\mathbb{C}[x]$-linear combination of $f_1(x, Y), \ldots, f_r(x, Y)$ says that a linear map whose matrix has polynomial entries in $Y$ is not surjective, that is, that all its maximal minors vanish. By the projective Nullstellensatz, $\pi(V)$ is the intersection of these algebraic sets over all $k$. The case $A = \mathbb{P}^m$ follows by covering $\mathbb{P}^m$ with the affine charts $\{y_i = 1\}$.

## Sources

- Stephen Melczer, *An Invitation to Analytic Combinatorics: From One to Several Variables*, Texts & Monographs in Symbolic Computation, Springer, 2021; read in the author's submitted manuscript (2020), with that manuscript's numbering and page numbers: §5.3.4, Definitions 5.12 and 5.13 and Proposition 5.12 with its proof, pp. 237–239. <https://melczer.ca/files/Melczer-SubmittedManuscript.pdf>
