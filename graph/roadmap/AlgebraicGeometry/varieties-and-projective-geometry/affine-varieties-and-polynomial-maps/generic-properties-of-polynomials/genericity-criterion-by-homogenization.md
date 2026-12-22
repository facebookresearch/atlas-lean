# A genericity criterion by homogenization

Let $S$ be a collection of complex polynomials in two sets of variables $z = (z_1, \ldots, z_n)$ and $c = (c_1, \ldots, c_m)$. For $f \in S$ of degree $e$ in the variables $z$, its homogenization with respect to $z$ is $\tilde f(z_0, z, c) = z_0^{e} f(z_1/z_0, \ldots, z_n/z_0, c)$, and $\tilde S$ is the collection of these homogenizations. Suppose there is $a \in \mathbb{C}^m$ such that the polynomials of $\tilde S$ have no common zero in $\mathbb{P}^n$ after the substitution $c = a$. Then there is a proper algebraic subset $C \subsetneq \mathbb{C}^m$, that is, the common zero set of a collection of polynomials that is not all of $\mathbb{C}^m$, such that $b \in C$ whenever the polynomials of $S$ have a common zero of the form $(w, b) \in \mathbb{C}^{n+m}$ with $w \in \mathbb{C}^n$.

## Depends on

- [Projective space](../../degrees-intersections-and-resultants/b-zout-s-theorem/proj-space.md)

## Proof depends on

- [Projection along projective space preserves algebraic sets](projection-along-projective-space-preserves-algebraic-sets.md)

## Proof outline

The common zeros of $\tilde S$ in $\mathbb{P}^n \times \mathbb{C}^m$ form an algebraic set, so its projection $C$ to $\mathbb{C}^m$ is algebraic. A common zero $(w, b)$ of $S$ gives the common zero $((1 : w), b)$ of $\tilde S$, so $b \in C$, and $a \notin C$, so $C \ne \mathbb{C}^m$.

## Sources

- Stephen Melczer, *An Invitation to Analytic Combinatorics: From One to Several Variables*, Texts & Monographs in Symbolic Computation, Springer, 2021; read in the author's submitted manuscript (2020), with that manuscript's numbering and page numbers: §5.3.4, Definition 5.14 and Corollary 5.7 with its proof, p. 239. <https://melczer.ca/files/Melczer-SubmittedManuscript.pdf>
