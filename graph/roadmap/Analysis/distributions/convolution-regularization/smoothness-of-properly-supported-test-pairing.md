# Smoothness of a distribution pairing with a properly supported test family

**Theorem (Dyatlov, Proposition 6.3, proper-projection case).** Let $U\subseteq\mathbb R^n$ and $V\subseteq\mathbb R^m$ be open, let $T$ be a distribution on $V$, and let $\psi:U\times V\to\mathbb C$ be smooth. Assume that the parameter projection $(x,y)\mapsto x$ is proper on $\operatorname{supp}\psi$: for every compact $K\subseteq U$, the set $(K\times V)\cap\operatorname{supp}\psi$ is compact. Then each slice $\psi(x,\cdot)$ is a test function on $V$, and $F(x)=\langle T,\psi(x,\cdot)\rangle$ is smooth on $U$. For every multi-index $\alpha\in\mathbb N_0^n$ and every $x\in U$,

$$
\partial_x^\alpha F(x)=\langle T,\partial_x^\alpha\psi(x,\cdot)\rangle.
$$

## Depends on

- [Of Is Test Function On](../spaces-of-test-functions/of-is-test-function-on.md)
- [Mixed Partial](../spaces-of-test-functions/mixed-partial.md)

## Proof depends on

- [Convergence of test functions](../spaces-of-test-functions/convergence-of-test-functions.md)

## Proof

Fix $x\in U$ and take a closed ball $K\subseteq U$ centered at $x$ with positive radius. Projecting $(K\times V)\cap\operatorname{supp}\psi$ onto $V$ gives a common compact support for the slices over $K$. The same support works for every parameter derivative, because differentiation does not enlarge support.

On tests with this support, the distribution is bounded by a constant times the $C^N$ norm for some $N$, taking suprema of the $y$-derivatives through order $N$. Smoothness on the compact product gives convergence of nearby slices in this norm, so $F$ is continuous. For the $j$th coordinate vector $e_j$, the same uniform control of the $y$-derivatives gives

$$
\left\|\frac{\psi(x+t e_j,\cdot)-\psi(x,\cdot)}{t}-\partial_{x_j}\psi(x,\cdot)\right\|_{C^N}\longrightarrow 0
\qquad(t\to 0,\ t\ne 0).
$$

Applying the distribution bound gives the first derivative formula. Applying the same argument to successive parameter derivatives gives the stated formula at every order and continuity of those derivatives.

## Sources

- Semyon Dyatlov, [*Lecture notes for 18.155: distributions, elliptic regularity, and applications to PDEs*](https://math.mit.edu/~dyatlov/18.155/155-notes.pdf#page=68), 1 December 2026, §6.1.1, Proposition 6.3, pp. 68–69, especially the proper-projection hypothesis and the estimates for (6.8) and (6.9).
