# Hadamard well-posedness and ill-posedness of operator equations

Let $R$ be a semiring and let $M$ and $N$ be $R$-modules whose underlying additive commutative monoids carry topologies. A continuous $R$-linear map $f : M \to N$ is **invertible** if it is a linear equivalence with continuous inverse. The module operations need not be continuous.

Let $X$ and $Y$ be normed spaces over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ and let $T : X \to Y$ be a bounded linear operator. The linear operator equation

$$
T x = y
$$

is **well-posed in the sense of Hadamard** exactly when $T$ is invertible as a continuous linear map. In terms of solutions, this means that all three of the following hold:

1. **Existence:** for every $y \in Y$ there exists $x \in X$ with $T x = y$ (that is, $T$ is surjective).
2. **Uniqueness:** for every $y \in Y$ there is at most one $x \in X$ with $T x = y$ (that is, $\ker T = \{0\}$).
3. **Stability:** the inverse map $T^{-1} : Y \to X$ is continuous with respect to the norm topologies on $Y$ and $X$.

The equation is **ill-posed** if it is not well-posed, that is, if at least one of (1)–(3) fails.

## Sources

- Mathlib, [`ContinuousLinearMap.IsInvertible`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/ContinuousLinearMap/Invertible.lean#L37-L38).
- H. W. Engl, M. Hanke, and A. Neubauer, [*Regularization of Inverse Problems*](https://doi.org/10.1007/978-94-009-1740-8), Mathematics and Its Applications 375, Springer, 1996: Section 1.1.
- A. Kirsch, [*An Introduction to the Mathematical Theory of Inverse Problems*](https://doi.org/10.1007/978-3-030-63343-1), 3rd ed., Applied Mathematical Sciences 120, Springer, 2021: Section 1.1.
