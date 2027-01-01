# Augmented singular value test for a solvable linear system

Let $m,n$ be nonnegative integers. An exact system has matrix $A\in\mathbb R^{m\times n}$ and right-hand side $b\in\mathbb R^m$. Let $\tilde A,\tilde b$ be arbitrary observations of the same sizes. Write $[A,b]$ for $A$ with $b$ appended as its last column. Use the Euclidean norm for vectors and its induced operator norm for matrices.

If $A\kappa=b$ for some $\kappa\in\mathbb R^n$, then

$$
\sigma_{n+1}([\tilde A,\tilde b])
\le \|[\tilde A-A,\tilde b-b]\|
\le \|\tilde A-A\|+\|\tilde b-b\|.
$$

Here $\sigma_{n+1}$ is the $(n+1)$-st singular value in decreasing order with multiplicities, padded with zeros. It has index $n$ when counting from zero. The inequalities do not require $m>n$ or full column rank.

## Sources

- Heather A. Harrington, Kenneth L. Ho and Nicolette Meshkat, "A Parameter-Free Model Comparison Test Using Differential Algebra", *Complexity* 2019 (2019), 6041981, <https://doi.org/10.1155/2019/6041981>. Preprint version: arXiv:1603.09730v1 (2016), Section 3.2, Theorem 3.2, equation (3.3).
