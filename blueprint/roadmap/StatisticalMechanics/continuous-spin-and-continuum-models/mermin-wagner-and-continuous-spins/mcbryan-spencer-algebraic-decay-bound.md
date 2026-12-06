# McBryan–Spencer algebraic decay bound for the 2D XY model

For the nearest-neighbor two-dimensional $O(2)$ (XY) model at any $\beta > 0$, complex translation of the spin angles yields an explicit power-law upper bound $\langle S_0 \cdot S_x \rangle_\beta \le C (1 + \|x\|_2)^{-c/\beta}$ on two-point correlations.

Consider the nearest-neighbor classical $O(2)$ (XY) model on $\mathbb{Z}^2$ with zero external field and inverse temperature $\beta > 0$, where $S_x = (\cos\theta_x, \sin\theta_x) \in \mathbb{S}^1$ and $H_\Lambda(\theta) = -\sum_{\{x,y\}} \cos(\theta_x - \theta_y)$.

**Theorem (McBryan–Spencer, 1977).** For every $\beta > 0$ and every $\varepsilon \in (0, 1)$, there exists a constant $C = C(\beta, \varepsilon) > 0$ such that for every finite box $\Lambda \Subset \mathbb{Z}^2$ with free or periodic boundary conditions (and hence for every infinite-volume limit thereof) and every $x, y \in \Lambda$,

$$
0 \le \langle \cos(\theta_x - \theta_y) \rangle_{\Lambda;\beta} \le C\, (1 + \|x - y\|_2)^{-(1 - \varepsilon)/(2\pi \beta)}.
$$

More sharply, for any fixed $x \neq y$, using the discrete Green's function $G_\Lambda$ of the two-dimensional lattice Laplacian with $a_z = \frac{1}{\beta}(G_\Lambda(z, x) - G_\Lambda(z, y))$, shifting each angle into the complex plane by $\theta_z \mapsto \theta_z + i a_z$ yields

$$
\langle e^{i(\theta_x - \theta_y)} \rangle_{\Lambda;\beta} \le \exp\Big(-\frac{1}{2\beta} \big(G_\Lambda(x, x) + G_\Lambda(y, y) - 2 G_\Lambda(x, y)\big) + O(1)\Big),
$$

which reproduces the $O(\|x - y\|_2^{-1/(2\pi\beta)})$ power-law envelope and quantitatively strengthens the Mermin–Wagner no-magnetization theorem in $d = 2$.

## Depends on

- [Classical O(N) spin model on Z^d](classical-on-lattice-spin-model.md): classical $O(2)$ nearest-neighbor spin model on $\mathbb{Z}^2$

## Proof depends on

- [Classical O(N) spin model on Z^d](classical-on-lattice-spin-model.md): finite-volume $O(2)$ Gibbs expectation with trigonometric pair coupling

## Sources

- O. A. McBryan and T. Spencer, "On the decay of correlations in $SO(n)$-symmetric ferromagnets", *Communications in Mathematical Physics* 53 (1977), 299–302, Theorem 1, [doi:10.1007/BF01609854](https://doi.org/10.1007/BF01609854).
- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, Theorem 9.10, [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603).
