# Hadamard well-posedness and ill-posedness of operator equations

An operator equation $T x = y$ between normed spaces is Hadamard well-posed if solutions exist for all data, are unique, and depend continuously on the right-hand side; failure of any of these three conditions makes the problem ill-posed.

Let $X$ and $Y$ be normed spaces over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ and let $T : X \to Y$ be a bounded linear operator. The linear operator equation

$$
T x = y
$$

is **well-posed in the sense of Hadamard** if all three of the following hold:

1. **Existence:** for every $y \in Y$ there exists $x \in X$ with $T x = y$ (that is, $T$ is surjective).
2. **Uniqueness:** for every $y \in Y$ there is at most one $x \in X$ with $T x = y$ (that is, $\ker T = \{0\}$).
3. **Stability:** the inverse map $T^{-1} : Y \to X$ is continuous with respect to the norm topologies on $Y$ and $X$.

The equation is **ill-posed** if at least one of (1)–(3) fails.

## Depends on

None.

## Proof depends on

None.

## Sources

- H. W. Engl, M. Hanke, and A. Neubauer, [*Regularization of Inverse Problems*](https://doi.org/10.1007/978-94-009-1740-8), Mathematics and Its Applications 375, Springer, 1996: Section 1.1.
- A. Kirsch, [*An Introduction to the Mathematical Theory of Inverse Problems*](https://doi.org/10.1007/978-3-030-63343-1), 3rd ed., Applied Mathematical Sciences 120, Springer, 2021: Section 1.1.
