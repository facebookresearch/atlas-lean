# Values represented by a diagonal form with an isotropic vector outside its radical

Let
$K$ be a field in which $2 \neq 0$, let $\iota$ be a finite type and let
$a, x \colon \iota \to K$ with
$\sum_j a_j x_j^2 = 0$. If $a_i \neq 0$ and $x_i \neq 0$ for some $i \in \iota$, then for every
$t \in K$ there is $y \colon \iota \to K$ with $\sum_j a_j y_j^2 = t$.

When every $a_j \neq 0$, the form $\sum_j a_j y_j^2$ is nondegenerate and this is the diagonal case
of `QuadraticMap.Nondegenerate.exists_apply_eq_of_isotropic`; here only the coefficient at one
nonzero coordinate of the zero needs to be nonzero. The proof is the one of the source with
$w = e_i$: $y = s x + e_i$ for the $s \in K$ with $2 s a_i x_i + a_i = t$.

## Sources

- A. V. Sutherland, *18.782 Introduction to Arithmetic Geometry*, MIT, Fall 2013, lecture notes, Lecture 9, Theorem 9.9 and its proof, p. 3, <https://math.mit.edu/classes/18.782/2013fa/LectureNotes9.pdf>.
