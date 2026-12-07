# Averaging theorem for cyclic Lotka–Volterra

This page concerns the stochastic cyclic Lotka–Volterra (rock–paper–scissors) particle system with $N$ individuals. It asks how the slow variable $z = x_0x_1x_2$ behaves on long time scales for large $N$, once the fast oscillations along the deterministic periodic orbits are averaged out.

**Model.** $N$ individuals each occupy one of three cyclically ordered states $i \in \mathbb{Z}_3$ (indices are taken modulo 3). With $x = (x_0, x_1, x_2)$ the vector of state fractions on the grid $S_N = \{x \in \frac1N\mathbb{N}^3 : \sum_i x_i = 1\}$, each individual in state $i$ moves to state $i+1$ at rate $a + N x_{i+1}$ (spontaneous switching at rate $a \ge 0$ plus an extensive interaction with the next state); the generator is

$$L_N f(x) = N\sum_{i \in \mathbb{Z}_3} x_i(a + N x_{i+1})\big(f(x + u_i/N) - f(x)\big), \qquad u_i = v_{i+1} - v_i,$$

where $v_i$ is the vertex of the simplex whose $i$-th coordinate is $1$ and whose other coordinates are $0$. Write $X_N(t)$ for the Markov process on $S_N$ with generator $L_N$, and $\Rightarrow$ for convergence in law.

**Fast loops.** For $N \to \infty$ on short time scales $O(1/N)$ the fractions follow the cyclic Lotka–Volterra flow $\dot x_i = x_i(x_{i-1} - x_{i+1})$, which conserves $z(x) = x_0x_1x_2 \in (0, \tfrac1{27})$: the simplex interior is foliated by periodic orbits of period $T(z)$, with $T(z) \to 2\pi\sqrt{3}$ as $z \to \tfrac1{27}$ and $T(z) \sim -3\ln z$ as $z \to 0$. For a function $g$ on the loop $\{z(x) = z\}$, $\langle g\rangle_z = \frac1{T(z)}\int_0^{T(z)} g(x(t))\,dt$ is its time average along the periodic orbit $x(t)$ of this flow on that loop. Below, $W$ is a standard Brownian motion, and the time horizon $T > 0$ is distinct from the period $T(z)$.

**Theorem.** Let $m(z) = -\langle x_{i+1}\dot x_i\rangle_z$ be the orbit average along the loop $\{z(x) = z\}$ (independent of $i$), equivalently $m = -A/T$ with $A(z)$ the signed area of the loop, $A' = T$. Let $Z_N(t) = z(X_N(t))$ and suppose $Z_N(0) \Rightarrow z_0 \in (0, \tfrac1{27})$. If $a \ge 1$ or $a = 0$, then for every $T > 0$, $Z_N$ converges in law on $[0,T]$ to the weak solution of

$$dZ = 3\big(a\,m(Z) - Z\big)\,dt + \sqrt{6\,Z\,m(Z)}\,dW, \qquad Z(0) = z_0,$$

whose generator is $\mathcal{L}_{\mathrm{avg}}f = 3(am - z)f' + 3zm f''$. For $0 < a < 1$ the sequence is tight and every limit point is a weak solution of the same equation.

## Depends on

None.

## Proof depends on

- [Boundary classification of the averaged SDE](boundary-classification-of-the-averaged-sde.md)

## Proof sketch

The generator splits as $N\mathcal{L}_{\mathrm{fast}} + \mathcal{L}_{\mathrm{slow}} + o(1)$, with $\mathcal{L}_{\mathrm{fast}}$ the Lotka–Volterra vector field and $\mathcal{L}_{\mathrm{slow}}$ containing the spontaneous drift $a\sum_i x_i u_i$ and the demographic diffusion $\tfrac12\sum_i x_ix_{i+1}(u_i,u_i)$. Since $z$ is invariant under the fast flow, only $\mathcal{L}_{\mathrm{slow}}(f\circ z)$ survives, and averaging its coefficients over a period of the fast loop yields the one-dimensional operator. Spontaneous switching ($a$) pushes orbits towards the centre, while demographic noise pushes them outwards. Tightness holds for every $a$; convergence of the whole sequence uses uniqueness of the weak solution, which holds for $a \ge 1$ and $a = 0$.

## Sources

- Julien Barré, Bastien Fernandez and Grégoire Panel, "Slow-fast dynamics in stochastic Lotka–Volterra systems", *Annales de l'Institut Henri Poincaré, Probabilités et Statistiques* 61 (2025), 1878–1896, <https://doi.org/10.1214/24-aihp1467>. Preprint version: arXiv:2205.04370 (2022), Section 3 (main averaging theorem), <https://doi.org/10.48550/arXiv.2205.04370>.
