# Hasse–Minkowski theorem for diagonal binary forms over $\mathbb{Q}$

Let $a, b$ be rational
numbers. If $a x^2 + b y^2 = 0$ has a solution $(x, y) \neq (0, 0)$ in $\mathbb{R}^2$ and in
$\mathbb{Q}_p^2$ for every prime $p$, then it has a solution $(x, y) \neq (0, 0)$ in
$\mathbb{Q}^2$.

The source states it for $a, b \neq 0$; the Lean statement needs no such hypothesis, as the square
criterion `exists_ne_zero_mul_sq_add_mul_sq_eq_zero_iff` holds for all $a, b$.

## Sources

- A. V. Sutherland, *18.782 Introduction to Arithmetic Geometry*, MIT, Fall 2013, Lecture 11, proof of Theorem 11.12, case $n = 2$, p. 4, <https://math.mit.edu/classes/18.782/2013fa/LectureNotes11.pdf>.
