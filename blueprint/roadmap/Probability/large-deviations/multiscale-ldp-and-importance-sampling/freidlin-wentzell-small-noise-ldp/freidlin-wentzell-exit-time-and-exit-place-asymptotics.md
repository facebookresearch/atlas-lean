# Freidlin–Wentzell exit-time and exit-place asymptotics from a domain

For a small-noise diffusion started inside the basin of attraction $D$ of an asymptotically stable equilibrium $x_0$, the first exit time $\tau^\varepsilon$ scales exponentially as $\exp(\bar{V}/\varepsilon)$ and the exit location concentrates near the minimizers of $V(x_0, \cdot)$ on $\partial D$.

Let $D \subset \mathbb{R}^d$ be a bounded open domain with smooth boundary $\partial D$ and outward unit normal $\nu$. Let $b : \mathbb{R}^d \to \mathbb{R}^d$ and $\sigma : \mathbb{R}^d \to \mathbb{R}^{d \times d}$ be smooth, bounded, and globally Lipschitz with $\sigma\sigma^\top$ uniformly elliptic, and assume:

1. $x_0 \in D$ is the unique equilibrium of $\dot{\varphi} = b(\varphi)$ in $\bar{D}$, and every deterministic trajectory $\dot{\varphi} = b(\varphi)$ starting in $\bar{D}$ remains in $D$ for all $t > 0$ and converges to $x_0$ as $t \to \infty$;
2. $b(z) \cdot \nu(z) < 0$ for every $z \in \partial D$ (inward-pointing drift on the boundary), and every point on $\partial D$ is reachable from $x_0$ with finite action so $\bar{V} := \inf_{z \in \partial D} V(x_0, z) \in (0, \infty)$.

Let $\tau^\varepsilon := \inf\{t \ge 0 : X^\varepsilon_t \notin D\}$ be the first exit time of $dX^\varepsilon_t = b(X^\varepsilon_t)\,dt + \sqrt{\varepsilon}\,\sigma(X^\varepsilon_t)\,dW_t$.

**Theorem (Freidlin–Wentzell exit law).** For every initial point $x \in D$ and every $\delta > 0$:

1. *(Logarithmic exit time.)* $\lim_{\varepsilon \downarrow 0} \mathbb{P}_x\bigl(e^{(\bar{V} - \delta)/\varepsilon} < \tau^\varepsilon < e^{(\bar{V} + \delta)/\varepsilon}\bigr) = 1$, and

$$
\lim_{\varepsilon \downarrow 0} \varepsilon \log \mathbb{E}_x[\tau^\varepsilon] = \bar{V};
$$

2. *(Exit place concentration.)* If $N \subset \partial D$ is closed with $\inf_{z \in N} V(x_0, z) > \bar{V}$, then $\lim_{\varepsilon \downarrow 0} \mathbb{P}_x(X^\varepsilon_{\tau^\varepsilon} \in N) = 0$. In particular, if $z^* \in \partial D$ is the unique minimizer of $V(x_0, \cdot)$ on $\partial D$, then $X^\varepsilon_{\tau^\varepsilon} \to z^*$ in probability as $\varepsilon \downarrow 0$.

## Depends on

- [Freidlin–Wentzell large deviation principle for small-noise diffusions](freidlin-wentzell-ldp-for-small-noise-sdes.md)
- [Freidlin–Wentzell quasipotential and Hamilton–Jacobi equation](quasipotential-and-freidlin-wentzell-hamilton-jacobi.md)

## Proof depends on

- [Freidlin–Wentzell large deviation principle for small-noise diffusions](freidlin-wentzell-ldp-for-small-noise-sdes.md)
- [Freidlin–Wentzell quasipotential and Hamilton–Jacobi equation](quasipotential-and-freidlin-wentzell-hamilton-jacobi.md)

## Sources

- A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer (2010; 2nd ed., orig. 1998), Chapter 5, Section 5.7, Theorem 5.7.11, [Springer](https://doi.org/10.1007/978-3-642-03311-7).
- M. I. Freidlin and A. D. Wentzell, *Random Perturbations of Dynamical Systems*, 3rd ed., Springer (2012), Chapter 4, Theorem 4.2.1 and Theorem 4.4.2, [Springer](https://doi.org/10.1007/978-3-642-25847-3).
