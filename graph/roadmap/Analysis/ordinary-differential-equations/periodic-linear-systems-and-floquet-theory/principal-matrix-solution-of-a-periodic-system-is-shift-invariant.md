# Shift invariance of the principal matrix solution of a periodic linear system

Let $n \ge 1$ and $T > 0$, and let $A : \mathbb{R} \to \mathbb{R}^{n \times n}$ be continuous and $T$-periodic, $A(t + T) = A(t)$ for every $t \in \mathbb{R}$. Let $t_0 \in \mathbb{R}$, and let $\Phi_1, \Phi_2 : \mathbb{R} \to \mathbb{R}^{n \times n}$ be differentiable with $\Phi_1'(t) = A(t)\, \Phi_1(t)$ and $\Phi_2'(t) = A(t)\, \Phi_2(t)$ for every $t \in \mathbb{R}$, $\Phi_1(t_0) = I$ and $\Phi_2(t_0 + T) = I$: principal matrix solutions of $\dot x = A(t) x$ at $t_0$ and at $t_0 + T$.

Then for every $t \in \mathbb{R}$,

$$
\Phi_2(t + T) = \Phi_1(t).
$$

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society (2012), Lemma 3.14 with the matrix initial value problem (3.83), §3.4 and §3.6, pp. 82 and 91, in the
  [author's preliminary version](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf).
