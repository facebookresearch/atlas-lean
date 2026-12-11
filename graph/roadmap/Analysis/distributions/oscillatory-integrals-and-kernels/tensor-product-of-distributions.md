# Tensor product of distributions

Two distributions on open sets $X$ and $Y$ have a unique distribution on $X \times Y$ that acts on products of test functions as the product of their actions.

Let $X \subseteq \mathbb{R}^{n_1}$ and $Y \subseteq \mathbb{R}^{n_2}$ be open, and let $u \in \mathcal{D}'(X)$ and $v \in \mathcal{D}'(Y)$. For $\varphi \in C_c^\infty(X)$ and $\psi \in C_c^\infty(Y)$ write $(\varphi \otimes \psi)(x, y) = \varphi(x)\psi(y)$.

**Theorem (Hörmander, Theorem 5.1.1).** There is a unique $w \in \mathcal{D}'(X \times Y)$ such that

$$
\langle w, \varphi \otimes \psi \rangle = \langle u, \varphi \rangle \langle v, \psi \rangle \qquad \text{for all } \varphi \in C_c^\infty(X),\ \psi \in C_c^\infty(Y).
$$

It is written $u \otimes v$, and for every $\Phi \in C_c^\infty(X \times Y)$,

$$
\langle u \otimes v, \Phi \rangle = \bigl\langle u_x, \langle v_y, \Phi(x, y) \rangle \bigr\rangle = \bigl\langle v_y, \langle u_x, \Phi(x, y) \rangle \bigr\rangle.
$$

## Depends on

- [Convergence of test functions](../spaces-of-test-functions/convergence-of-test-functions.md)

## Proof depends on

- [Convergence of test functions](../spaces-of-test-functions/convergence-of-test-functions.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, Section 5.1, Theorem 5.1.1, [DOI: 10.1007/978-3-642-61497-2](https://doi.org/10.1007/978-3-642-61497-2).
