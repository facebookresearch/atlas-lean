# Kato–Rellich perturbation theorem

A symmetric perturbation $B$ that is $A$-bounded with relative bound strictly less than $1$ preserves self-adjointness, essential self-adjointness, and semiboundedness of a self-adjoint operator $A$.

Let $A : D(A) \to \mathcal{H}$ and $B : D(B) \to \mathcal{H}$ be linear operators on a complex Hilbert space $\mathcal{H}$. The operator $B$ is **$A$-bounded** if $D(A) \subseteq D(B)$ and there exist real constants $a, b \ge 0$ such that

$$
\|B\psi\| \le a\,\|A\psi\| + b\,\|\psi\| \qquad \text{for all } \psi \in D(A).
$$

The infimum of all admissible constants $a$ is the **$A$-bound** of $B$. If the $A$-bound is $0$, $B$ is **infinitesimally $A$-bounded**.

**Theorem (Kato–Rellich).** Suppose $A$ is self-adjoint on $D(A)$ and $B$ is symmetric and $A$-bounded with $A$-bound strictly less than $1$ (so the inequality above holds for some $0 \le a < 1$ and $b \ge 0$). Then:

1. $A + B$ is self-adjoint on $D(A + B) = D(A)$ and essentially self-adjoint on every core of $A$.
2. If $A$ is bounded below by $M \in \mathbb{R}$ ($\langle \psi, A\psi \rangle \ge M\|\psi\|^2$ on $D(A)$), then $A + B$ is also bounded below by

$$
M - \max\!\left(\frac{b}{1 - a},\; a|M| + b\right).
$$

The proof shows that for $\mu > 0$ sufficiently large, $\|B(A \pm i\mu I)^{-1}\| < 1$, so $I + B(A \pm i\mu I)^{-1}$ is boundedly invertible by a Neumann series and $\operatorname{ran}(A + B \pm i\mu I) = \mathcal{H}$. The strict bound $a < 1$ is sharp: if $a = 1$, $A + B$ need only be essentially self-adjoint (Wüst's theorem) and may fail to be self-adjoint on $D(A)$ (e.g., $B = -A$).

## Depends on

- [Basic criterion for self-adjointness and essential self-adjointness](basic-criterion-for-self-adjointness.md)

## Proof depends on

- [Basic criterion for self-adjointness and essential self-adjointness](basic-criterion-for-self-adjointness.md)

## Sources

- M. Reed and B. Simon, *Methods of Modern Mathematical Physics II: Fourier Analysis, Self-Adjointness*, Academic Press, 1975 (ISBN 978-0-12-585002-5)., Chapter X, §X.2, Theorem X.12 (Kato–Rellich theorem and semiboundedness bound).
- T. Kato, *Perturbation Theory for Linear Operators*, 2nd ed., Classics in Mathematics, Springer, 1995. https://doi.org/10.1007/978-3-642-66282-9, Chapter V, §4.1, Theorem 4.3 (stability of self-adjointness under relatively bounded symmetric perturbations).
