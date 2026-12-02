# Cayley–Menger formula for the volume of a simplex

Let $n \ge 1$, let $p_0, \dots, p_n \in \mathbb{R}^n$ be any $n + 1$ points, write $d_{ij} = \lVert p_i - p_j \rVert$ for their Euclidean distances, and let $V$ be the Lebesgue measure of their convex hull. Let $\operatorname{CM}(p_0, \dots, p_n)$ be the determinant of the $(n + 2) \times (n + 2)$ symmetric matrix

$$
\begin{pmatrix}
0 & 1 & 1 & \cdots & 1 \\
1 & 0 & d_{01}^2 & \cdots & d_{0n}^2 \\
1 & d_{01}^2 & 0 & \cdots & d_{1n}^2 \\
\vdots & \vdots & \vdots & \ddots & \vdots \\
1 & d_{0n}^2 & d_{1n}^2 & \cdots & 0
\end{pmatrix},
$$

the Cayley–Menger determinant of the points. Then

$$
\operatorname{CM}(p_0, \dots, p_n) = (-1)^{n+1}\, 2^n\, (n!)^2\, V^2 .
$$

In particular $\operatorname{CM}(p_0, \dots, p_n) = 0$ exactly when the points are affinely dependent, and otherwise its sign is $(-1)^{n+1}$. For $n = 2$ the formula is Heron's formula ([Affine.Triangle.volume_eq_sqrt_mul_sub_mul_sub_mul_sub](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Volume/Triangle.lean#L76 "Affine.Triangle.volume_eq_sqrt_mul_sub_mul_sub_mul_sub")), and for $n = 3$ it expresses the volume of a tetrahedron through its six edge lengths.

$n!\,V$ is the absolute value of the determinant of the matrix $A$ whose rows are $(p_i, 1)$, and the Cayley–Menger matrix arises from $A A^{\mathsf T}$ and $B B^{\mathsf T}$, where $B$ replaces the last column of $A$ by zeros, by bordering and elementary row and column operations.

## Depends on

None. The Cayley–Menger determinant is defined in the statement and $V$ is the Lebesgue measure of the convex hull; the determinant formula for the volume enters only the proof.

## Proof depends on

- [Volume of a simplex as a determinant](simplex-volume-determinant.md): $n!\,V$ as the absolute value of a determinant.

## Sources

- I. Pak, *Lectures on Discrete and Polyhedral Geometry*, <https://www.math.ucla.edu/~pak/geompol8.pdf>, Theorem 34.5 (Cayley–Menger), with its proof in §41.6: $\operatorname{vol}^2(\Delta) = \frac{(-1)^{d-1}}{2^d\, d!^2} \det(\cdot)$ for every simplex $\Delta = (v_0 \dots v_d) \subset \mathbb{R}^d$; the computation there holds for affinely dependent points as well, where both sides vanish.
- Wikipedia, *Cayley–Menger determinant*, revision 1368189119 (7 August 2026), section "Definition": $v_n^2 = \frac{(-1)^{n+1}}{(n!)^2 2^n} \det(\cdot)$.
