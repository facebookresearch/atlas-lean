# Pecora–Carroll master stability function

Given a synchronous trajectory $s(t)$ of $\dot{s} = f(s)$ and coupling map $H$, the **master stability function** $\Lambda(\alpha)$ is the maximal Lyapunov exponent of $\dot{\xi} = [Df(s(t)) - \alpha DH(s(t))]\xi$. Its stability region $\mathcal{S} = \{\alpha > 0 : \Lambda(\alpha) < 0\}$ separates oscillator dynamics from network topology.

## Definition

Let $f, H : \mathbb{R}^m \to \mathbb{R}^m$ be $C^1$ and let $s : [0, \infty) \to \mathbb{R}^m$ be a bounded global solution of $\dot{s} = f(s)$ (for example, a periodic orbit or a typical trajectory on a chaotic attractor). For each real parameter $\alpha \in \mathbb{R}$ (or complex $\alpha \in \mathbb{C}$ for directed non-symmetric coupling matrices), consider the **master variational equation**

$$
\frac{d\xi}{dt} = \bigl(Df(s(t)) - \alpha\, DH(s(t))\bigr)\,\xi, \qquad \xi(0) \in \mathbb{R}^m,
$$

with fundamental solution matrix $\Phi_\alpha(t)$ ($\Phi_\alpha(0) = I_m$). The **master stability function** $\Lambda : \mathbb{R} \to [-\infty, \infty)$ is the maximal upper Lyapunov exponent of this linear nonautonomous system:

$$
\Lambda(\alpha) = \limsup_{t \to \infty} \frac{1}{t} \log \|\Phi_\alpha(t)\|.
$$

The **master stability region** is $\mathcal{S} = \{\alpha \in (0, \infty) : \Lambda(\alpha) < 0\}$. For a diffusively coupled network with symmetric graph Laplacian eigenvalues $0 = \lambda_1 \le \lambda_2 \le \cdots \le \lambda_N$ and coupling $\sigma > 0$, all transverse variational modes are linearly exponentially damped whenever $\sigma \lambda_k \in \mathcal{S}$ for every $k = 2, \dots, N$.

## Depends on

- [Diffusively coupled oscillator networks and variational splitting](diffusively-coupled-oscillator-network-and-variational-splitting.md)
- [Upper Lyapunov exponent](../entropy-dimension-and-lyapunov-exponents/lyapunov-upper-at.md)

## Proof depends on

None.

## Sources

- L. M. Pecora and T. L. Carroll, ["Master stability functions for synchronized coupled systems"](https://doi.org/10.1103/PhysRevLett.80.2109), *Physical Review Letters* 80 (1998), no. 10, 2109–2112, Section II.
- M. Barahona and L. M. Pecora, ["Synchronization in small-world systems"](https://doi.org/10.1103/PhysRevLett.89.054101), *Physical Review Letters* 89 (2002), no. 5, 054101.
