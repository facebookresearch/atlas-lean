# Asymptotic phase map and Winfree isochrons of a neural limit-cycle oscillator

Every point in the basin of attraction of a hyperbolically stable neural limit cycle has a unique asymptotic phase identifying the periodic orbit point it approaches, foliating the basin into codimension-one Winfree isochrons.

**Definition.** Let $\dot{x} = F(x)$ ($F \in C^2(\mathbb{R}^n, \mathbb{R}^n)$, $n \ge 2$) be a smooth autonomous neural oscillator with flow $\Phi_t$ admitting a hyperbolically stable $T$-periodic limit cycle ($T > 0$) $\Gamma = \{x_0(\phi) : \phi \in \mathbb{T}\}$ (with $\mathbb{T} = \mathbb{R}/T\mathbb{Z}$) (parametrized so $\Phi_t(x_0(\phi)) = x_0(\phi + t \bmod T)$), and let $\mathcal{B}(\Gamma) \subseteq \mathbb{R}^n$ be its open basin of attraction. The *asymptotic phase map* $\Theta : \mathcal{B}(\Gamma) \to \mathbb{T}$ assigns to each $x \in \mathcal{B}(\Gamma)$ the unique phase $\phi = \Theta(x) \in \mathbb{T}$ such that

$$
\lim_{t \to \infty} \bigl\|\Phi_t(x) - x_0(\phi + t)\bigr\|_2 = 0.
$$

For each $\phi \in \mathbb{T}$, the level set $\mathcal{I}(\phi) = \Theta^{-1}(\{\phi\})$ in $\mathcal{B}(\Gamma)$ is the *Winfree isochron* of phase $\phi$. By the stable-manifold theorem for hyperbolic periodic orbits (applied to isochrons by Guckenheimer 1975), $\Theta$ is $C^1$ on $\mathcal{B}(\Gamma)$ (and $C^k$ whenever $F \in C^k$), each $\mathcal{I}(\phi)$ is a $C^1$ codimension-one submanifold transverse to $\Gamma$ at $x_0(\phi)$, and $\Theta$ obeys the chain-rule identity

$$
\nabla\Theta(x) \cdot F(x) = 1 \qquad \text{for all } x \in \mathcal{B}(\Gamma).
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- A. T. Winfree, "Patterns of phase compromise in biological cycles," *Journal of Mathematical Biology* 1(1) (1974), 73–93. <https://doi.org/10.1007/BF02339491>
- J. Guckenheimer, "Isochrons and phaseless sets," *Journal of Mathematical Biology* 1(3) (1975), 259–273. <https://doi.org/10.1007/BF01273747>
- G. B. Ermentrout and D. H. Terman, *Mathematical Foundations of Neuroscience*, Springer, 2010, Ch. 8. <https://doi.org/10.1007/978-0-387-87708-2>
