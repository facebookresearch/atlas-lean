# Elsasser–Bullard–Gellman toroidal-velocity anti-dynamo theorem

A velocity field in a conducting sphere with no radial component cannot maintain a magnetic field.

## Statement

Let $a>0$, $V=\{|\mathbf{x}|<a\}$ and $\hat{V}=\{|\mathbf{x}|>a\}$, and let $\eta>0$ be constant. The velocity field $\mathbf{u}:\overline{V}\times[0,\infty)\to\mathbb{R}^3$ is smooth, incompressible ($\nabla\cdot\mathbf{u}=0$) and purely toroidal, meaning that $\mathbf{x}\cdot\mathbf{u}\equiv0$. Equivalently, $\mathbf{u}=\nabla\times(\mathcal{T}\mathbf{x})$ for a scalar $\mathcal{T}$. Let $\mathbf{B}$ satisfy the same induction problem as in Cowling's theorem: $\mathbf{B}$ is smooth on each closed region, continuous across $|\mathbf{x}|=a$, of order $|\mathbf{x}|^{-3}$ at infinity, and satisfies:

$$
\partial_t\mathbf{B}=\nabla\times(\mathbf{u}\times\mathbf{B})+\eta\nabla^2\mathbf{B}\ \text{in }V,\qquad\nabla\times\mathbf{B}=\mathbf{0}\ \text{in }\hat{V},\qquad\nabla\cdot\mathbf{B}=0\ \text{in }V\cup\hat{V}.
$$

Then the radial scalar $P=\mathbf{x}\cdot\mathbf{B}$ satisfies the passive scalar equation below in $V$, and $P$ is harmonic in $\hat{V}$:

$$
\partial_tP+\mathbf{u}\cdot\nabla{P}=\eta\nabla^2P.
$$

Consequently, the following holds:

$$
\lim_{t\to\infty}\int_{\mathbb{R}^3}|\mathbf{B}(\mathbf{x},t)|^2\,d^3\mathbf{x}=0.
$$

## Remarks

The scalar equation follows from the identity below, which holds for $\mathbf{x}\cdot\mathbf{u}=0$ and $\nabla\cdot\mathbf{u}=\nabla\cdot\mathbf{B}=0$, together with $\mathbf{x}\cdot\nabla^2\mathbf{B}=\nabla^2(\mathbf{x}\cdot\mathbf{B})$:

$$
\mathbf{x}\cdot\nabla\times(\mathbf{u}\times\mathbf{B})=-\mathbf{u}\cdot\nabla(\mathbf{x}\cdot\mathbf{B}).
$$

So the poloidal part of $\mathbf{B}$ decays. The toroidal part then has no source left and decays as well.

## Depends on

- [Alfvén's frozen-in magnetic flux theorem](alfven-frozen-in-magnetic-flux.md)
- [Cowling's axisymmetric anti-dynamo theorem](cowling-axisymmetric-antidynamo-theorem.md)

## Proof depends on

None.

## Sources

- Elsasser, W. M. (1946). Induction effects in terrestrial magnetism. Part I. Theory. *Physical Review* 69.
- Bullard, E. and Gellman, H. (1954). Homogeneous dynamos and terrestrial magnetism. *Philosophical Transactions of the Royal Society of London A* 247.
- Moffatt, H. K. and Dormy, E. (2019). *Self-Exciting Fluid Dynamos*. Cambridge University Press.
