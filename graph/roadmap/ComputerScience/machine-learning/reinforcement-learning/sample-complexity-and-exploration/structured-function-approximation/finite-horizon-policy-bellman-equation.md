# Finite-horizon policy Bellman equation

Let $H\ge 1$ be an integer, $\mathcal S$ a nonempty measurable space, and $\mathcal A$ a finite nonempty action set with the discrete sigma-algebra. For each $j\in\{1,\ldots,H\}$, let $r_j:\mathcal S\times\mathcal A\to[0,1]$ be measurable and let $P_j$ be a probability kernel from $\mathcal S\times\mathcal A$ to $\mathcal S$: $P_j(\cdot\mid x,a)$ is a probability measure, and $(x,a)\mapsto P_j(B\mid x,a)$ is measurable for each measurable $B\subseteq\mathcal S$. Fix a policy $\pi=(\pi_j)_{j=1}^H$ with each $\pi_j:\mathcal S\to\mathcal A$ measurable.

For $h\in\{1,\ldots,H\}$ and $(x,a)\in\mathcal S\times\mathcal A$, start both trajectories at $X_h=x$. For $j=h,\ldots,H-1$, the law of $X_{j+1}$ conditional on the trajectory through $(X_j,A_j)$ is $P_j(\cdot\mid X_j,A_j)$. Write $\mathbb E_{h,x}^\pi$ for expectation when $A_j=\pi_j(X_j)$ for $j=h,\ldots,H$, and $\mathbb E_{h,x,a}^\pi$ for expectation when $A_h=a$ and $A_j=\pi_j(X_j)$ for $j=h+1,\ldots,H$. Define

$$
V_h^\pi(x)=\mathbb E_{h,x}^\pi\!\left[\sum_{j=h}^H r_j(X_j,A_j)\right],\qquad Q_h^\pi(x,a)=\mathbb E_{h,x,a}^\pi\!\left[\sum_{j=h}^H r_j(X_j,A_j)\right].
$$

Set $V_{H+1}^\pi\equiv 0$. Then $V_h^\pi:\mathcal S\to[0,H-h+1]$ is measurable for each $h\in\{1,\ldots,H+1\}$, and for every $h\in\{1,\ldots,H\}$ and $(x,a)\in\mathcal S\times\mathcal A$,

$$
Q_h^\pi(x,a)=r_h(x,a)+\int_{\mathcal S} V_{h+1}^\pi(y)\,P_h(dy\mid x,a).
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, "Provably Efficient Reinforcement Learning with Linear Function Approximation", Conference on Learning Theory (COLT 2020), PMLR 125, arXiv:1907.05388v2, Section 2, equation (1), p. 4.
