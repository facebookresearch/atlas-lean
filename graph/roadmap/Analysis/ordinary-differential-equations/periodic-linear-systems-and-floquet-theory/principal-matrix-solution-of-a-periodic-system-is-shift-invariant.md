# Shift invariance of the principal matrix solution of a periodic linear system

Let $n \ge 1$ and $T > 0$, and let $A : \mathbb{R} \to \mathbb{R}^{n \times n}$ be continuous and $T$-periodic, $A(t + T) = A(t)$ for every $t \in \mathbb{R}$. For $t_0 \in \mathbb{R}$ let $\Pi(\cdot, t_0) : \mathbb{R} \to \mathbb{R}^{n \times n}$ be the principal matrix solution of $\dot x = A(t) x$ at $t_0$, the solution of $\partial_t \Pi(t, t_0) = A(t)\, \Pi(t, t_0)$ with $\Pi(t_0, t_0) = I$, so that $t \mapsto \Pi(t, t_0) x_0$ is the solution with value $x_0$ at $t_0$.

Then for all $t, t_0 \in \mathbb{R}$,

$$
\Pi(t + T, t_0 + T) = \Pi(t, t_0).
$$

## Expansion

Statement prerequisites:

- [Fundamental matrix of a linear system](../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md): the principal matrix solution $\Pi(\cdot, t_0)$.

Proof prerequisites:

- [Fundamental matrix of a linear system](../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md): uniqueness of the solution of the matrix initial value problem.

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society (2012), Lemma 3.14 with the matrix initial value problem (3.83), §3.4 and §3.6, pp. 82 and 91, in the
  [author's preliminary version](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf).
