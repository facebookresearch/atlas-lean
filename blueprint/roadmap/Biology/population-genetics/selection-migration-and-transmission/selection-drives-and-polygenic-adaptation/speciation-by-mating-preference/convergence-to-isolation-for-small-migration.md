# Convergence to isolation for small migration

This page asks where solutions of the deterministic two-patch mating-preference model go, and how fast. The setting has strict mating preference and small migration, and type A starts in the majority in patch 1 while type a starts in the majority in patch 2.

**Model.** Individuals carry one of two types $\alpha \in \{A, a\}$ and live in two patches $i \in \{1,2\}$. The types are ecologically and demographically equivalent and differ only in mating preference. Let $z_{\alpha,i}$ be the rescaled density of type $\alpha$ in patch $i$, let $\bar\alpha$ be the other type, and let $\bar i$ be the other patch. The large-population limit is

$$
\frac{d z_{\alpha,i}}{dt} = z_{\alpha,i}\left[ b\,\frac{\beta z_{\alpha,i} + z_{\bar\alpha,i}}{z_{\alpha,i} + z_{\bar\alpha,i}} - d - c\,(z_{\alpha,i} + z_{\bar\alpha,i}) - p\,\frac{z_{\bar\alpha,i}}{z_{\alpha,i} + z_{\bar\alpha,i}} \right] + p\,\frac{z_{A,\bar i}\, z_{a,\bar i}}{z_{A,\bar i} + z_{a,\bar i}},
$$

where $b > 0$ is the birth rate between unlike mates and $\beta \ge 1$ is the mating-preference factor (like mates are $\beta$ times more likely to produce viable offspring). Also, $0 \le d < b$ is the intrinsic death rate, $c > 0$ is the competition intensity, and $p \ge 0$ is the migration rate (an individual migrates at a rate proportional to the frequency of the other type in its patch). Coordinates are ordered $(z_{A,1}, z_{a,1}, z_{A,2}, z_{a,2})$, and $z(t)$ is the solution at time $t$. Set $\zeta = (\beta b - d)/c$ and

$$
p_0 = \frac{\sqrt{b(\beta - 1)\,[\,b(3\beta + 1) - 4d\,]} - b(\beta - 1)}{2}.
$$

Let $\mathcal{D}$ be the set of states with $z_{A,1} > z_{a,1}$ and $z_{a,2} > z_{A,2}$. Set $z_{\min} = \frac{b(\beta+1) - 2d - p}{2c}$ and $z_{\max} = \frac{2b\beta - 2d + p}{2c}$. Let $\mathcal{K}_p$ be the subset of $\mathcal{D}$ on which both patch totals lie in $[z_{\min}, z_{\max}]$:

$$
\mathcal{K}_p = \left\{ z \in \mathcal{D} :\ z_{\min} \le z_{A,i} + z_{a,i} \le z_{\max} \text{ for } i = 1, 2 \right\}.
$$

Here $\|\cdot\|$ is a norm on $\mathbb{R}^4$. The symbols $k_1$ and $k_2$ denote two positive real constants that do not depend on the time $t$. They may depend on the model parameters $b, \beta, d, c, p$ and on the initial state $z(0) \in \mathcal{K}_p$.

**Theorem.** Let $\beta > 1$ and $p < p_0$. Every solution starting in $\mathcal{D} = \{z_{A,1} > z_{a,1},\ z_{a,2} > z_{A,2}\}$ (type $A$ in the majority in patch 1, type $a$ in patch 2) converges to the isolated state $(\zeta,0,0,\zeta)$, and exponentially fast, $\|z(t) - (\zeta,0,0,\zeta)\| \le k_1 e^{-k_2 t}$ for all $t \ge 0$, with positive constants $k_1, k_2$ as above, from the invariant subset $\mathcal{K}_p \subset \mathcal{D}$.

## Depends on

None.

## Proof depends on

- [Lyapunov's direct method and Lyapunov's instability theorem](../../../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md)

## Expansion

The convergence proof uses a Lyapunov function $V(z) = \ln\left(\frac{z_{A,1}+z_{a,1}}{z_{A,1}-z_{a,1}}\cdot\frac{z_{a,2}+z_{A,2}}{z_{a,2}-z_{A,2}}\right)$ that is non-increasing on $\mathcal{K}_p$, with $\dot V \le -C_1 (z_{a,1} + z_{A,2})$ for a constant $C_1 > 0$ when $p < p_0$. This comes after showing that solutions from $\mathcal{D}$ enter the invariant set $\mathcal{K}_p$ in finite time. Simulations suggest convergence for all $p$, which the paper states as a conjecture.

## Sources

- Camille Coron, Manon Costa, Hélène Leman and Charline Smadi, *A stochastic model for speciation by mating preferences*, J. Math. Biol. 76(6) (2018), 1421–1463. <https://doi.org/10.1007/s00285-017-1175-9> Theorem 2 (numbering of the preprint arXiv:1603.01027).
