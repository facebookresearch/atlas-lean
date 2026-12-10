# Polyhedral cones, H-polyhedra, and recession cones

An H-polyhedron in $\mathbb{R}^n$ is the intersection of finitely many closed affine halfspaces, a polyhedral cone is the homogeneous case with right-hand side zero, a finitely generated cone is the set of nonnegative linear combinations of finitely many vectors, and the recession cone collects all directions along which every point can move arbitrarily far inside the polyhedron.

Let $n \ge 0$ and $m \ge 0$ be integers, $A \in \mathbb{R}^{m \times n}$, and $b \in \mathbb{R}^m$.

1. The **H-polyhedron** defined by $(A, b)$ is

$$
P(A, b) = \{ x \in \mathbb{R}^n : A x \le b \},
$$

where the inequality is componentwise (when $m = 0$, $P(A, b) = \mathbb{R}^n$). It is a **rational polyhedron** when $A \in \mathbb{Q}^{m \times n}$ and $b \in \mathbb{Q}^m$, and a **polytope** when it is bounded.

2. A **polyhedral cone** is an H-polyhedron of the form $C = P(A, 0) = \{ x \in \mathbb{R}^n : A x \le 0 \}$.

3. For a finite set $R \subseteq \mathbb{R}^n$, the **finitely generated cone** spanned by $R$ is

$$
\operatorname{cone}(R) = \left\{ \sum_{r \in R} \lambda_r r : \lambda_r \in \mathbb{R}_{\ge 0} \text{ for all } r \in R \right\},
$$

with $\operatorname{cone}(\emptyset) = \{0\}$.

4. For a nonempty convex set $P \subseteq \mathbb{R}^n$, its **recession cone** (or characteristic cone) is

$$
\operatorname{rec}(P) = \{ d \in \mathbb{R}^n : x + \lambda d \in P \text{ for all } x \in P \text{ and all } \lambda \ge 0 \}.
$$

When $P = P(A, b)$ is nonempty, $\operatorname{rec}(P) = \{ d \in \mathbb{R}^n : A d \le 0 \}$, independent of $b$, and its **lineality space** $\operatorname{lin}(P)$ is $\operatorname{rec}(P) \cap (-\operatorname{rec}(P))$, which equals $\ker(A)$. A polyhedron is **pointed** if $\operatorname{lin}(P) = \{0\}$.

## Depends on

- [Convex set](../../../Geometry/convex-geometry/convex-set.md)

## Proof depends on

None.

## Sources

- A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986 (paperback 1998), Ch. 7–8 (§7.1–7.2, §8.2), <https://www.wiley.com/en-us/Theory+of+Linear+and+Integer+Programming-p-9780471982326>
- G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995, Lecture 1, pp. 27–31, <https://doi.org/10.1007/978-1-4613-8431-1>
