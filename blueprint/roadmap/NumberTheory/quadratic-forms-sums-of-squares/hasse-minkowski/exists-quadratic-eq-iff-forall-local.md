# Hasse–Minkowski theorem for representations of rationals

Let
$f(x) = \sum_{i,j=1}^n a_{ij} x_i x_j$ with $a_{ij} = a_{ji} \in \mathbb{Q}$ and
$\det(a_{ij}) \neq 0$, and let $c \in \mathbb{Q}$. Then $f(x) = c$ has a solution
$x \in \mathbb{Q}^n$ if and only if it has a solution $x \in \mathbb{R}^n$ and a solution
$x \in \mathbb{Q}_p^n$ for every prime $p$.

The value $c = 0$ is allowed: then $x = 0$ is a solution over every field.

The proof diagonalizes $f$ over $\mathbb{Q}$ to $w_1 y_1^2 + \dots + w_n y_n^2$, where every
$w_k \neq 0$ as $\det(a_{ij}) \neq 0$, and applies `Rat.exists_diagonal_eq_iff_forall_local`.

The statement follows from A. V. Sutherland, *18.782 Introduction to Arithmetic Geometry*, MIT,
Fall 2013, Lecture 11, Theorem 11.12, p. 4, which is about representing $0$,
<https://math.mit.edu/classes/18.782/2013fa/LectureNotes11.pdf>, by the argument in the proof of
Lemma 10.2, Lecture 10, p. 1: a nondegenerate form that represents $0$ represents every element,
<https://math.mit.edu/classes/18.782/2013fa/LectureNotes10.pdf>.
