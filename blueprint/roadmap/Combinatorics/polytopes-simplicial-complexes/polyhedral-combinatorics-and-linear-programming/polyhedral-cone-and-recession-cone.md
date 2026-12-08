# Recession cone and lineality space of an H-polyhedron

Let $m, n \ge 0$ be integers, $A \in \mathbb{R}^{m \times n}$ and $b \in \mathbb{R}^m$, and suppose that the [H-polyhedron](polyhedra-and-cones-basic-definitions/h-polyhedron.md) $P = P(A, b) = \{ x \in \mathbb{R}^n : A x \le b \}$ (inequality componentwise) is nonempty. Then its [recession cone](polyhedra-and-cones-basic-definitions/recession-cone.md)

$$
\operatorname{rec}(P) = \{ d \in \mathbb{R}^n : x + t d \in P \text{ for all } x \in P \text{ and all } t \ge 0 \}
$$

is the [polyhedral cone](polyhedra-and-cones-basic-definitions/polyhedral-cone.md) $\{ d \in \mathbb{R}^n : A d \le 0 \}$, independent of $b$, and its [lineality space](polyhedra-and-cones-basic-definitions/lineality-space.md) $\operatorname{rec}(P) \cap (-\operatorname{rec}(P))$ is $\ker(A) = \{ d \in \mathbb{R}^n : A d = 0 \}$.

## Sources

- A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986 (paperback 1998), Ch. 7–8 (§7.1–7.2, §8.2), <https://www.wiley.com/en-us/Theory+of+Linear+and+Integer+Programming-p-9780471982326>
- G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995, Lecture 1, pp. 27–31, <https://doi.org/10.1007/978-1-4613-8431-1>
