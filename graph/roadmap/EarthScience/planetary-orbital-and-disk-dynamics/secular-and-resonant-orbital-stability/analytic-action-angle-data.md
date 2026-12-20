# Analytic action–angle data for exponential stability

Fix $n\ge3$, a nonempty bounded open region $U\subset\mathbb R^n$ and widths $r,s>0$. The angles lie in $\mathbb T^n=\mathbb R^n/(2\pi\mathbb Z)^n$. For an action set $D\subset U$ write $D_r$ for the union of closed complex Euclidean balls of radius $r$ centered in $D$, and $\mathbb T_s^n$ for the complex torus strip $\max_i|\operatorname{Im}\varphi_i|\le s$ with the same real periods.

Consider the real Hamiltonian

$$
H(I,\varphi)=h(I)+\varepsilon f(I,\varphi),\qquad
\dot I=-\partial_\varphi H,\qquad \dot\varphi=\partial_I H.
$$

Here $h$ and $f$ have bounded holomorphic extensions to neighborhoods of $U_r$ and $U_r\times\mathbb T_s^n$, respectively. For the quantitative estimates use the finite norm

$$
F=|f|_{U;r,s}=\sum_{k\in\mathbb Z^n}e^{s|k|_1}\sup_{I\in U_r}|f_k(I)|,
\qquad |k|_1=\sum_i |k_i|,
$$

where $f_k$ is the Fourier coefficient of $e^{\mathrm i k\cdot\varphi}$, with normalized angular measure. The same notation with other sets and widths means the same sum of suprema.

The steep analytic setting requires $h$ steep on $U$ with radius $r$, indices $\alpha_j$ and coefficients $C_j$. The frequency $\omega=\nabla h$ satisfies $0<w\le\|\omega\|\le W$ on $U$ and is $M$-Lipschitz on $U_r$, for constants $w,W,M>0$. For $d>0$ write $D^{-d}=\{I\in D:B(I,d)\subset D\}$, using open real Euclidean balls.

## Depends on

- [Steepness of an integrable Hamiltonian](steepness-of-an-integrable-hamiltonian.md)
- [Hamiltonian vector field](../../../Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/hamiltonian-vector-field.md)
- [Real-analytic functions](../../../Analysis/potential-theory/regularity-of-harmonic-functions/real-analytic-function.md)
- [Fourier coefficient on a circle](../../../Analysis/harmonic-analysis/fourier-series/fourier-basis-of-the-circle/coefficient.md), in each angle with period $2\pi$.

## Proof depends on

None.

## Sources

- M. Guzzo, L. Chierchia and G. Benettin, [*The Steep Nekhoroshev’s Theorem*](https://arxiv.org/pdf/1403.6776v1), §1.A–C, pp. 1, 3–4, (1), (3) and the domains and norms following (5). [Communications in Mathematical Physics 342 (2016)](https://doi.org/10.1007/s00220-015-2555-x).
- L. Biasco and L. Chierchia, [*On the topology of nearly-integrable Hamiltonians at simple resonances*](https://arxiv.org/pdf/1907.09434v1#page=2), §1, p. 2, (1)–(2), for the canonical equations. [Nonlinearity 33 (2020)](https://doi.org/10.1088/1361-6544/ab7a01).
