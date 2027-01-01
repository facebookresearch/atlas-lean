# Taylor–Proudman theorem

Proudman (1916) and Taylor (1917) state that in a steady, inviscid, barotropic flow in a uniformly rotating frame, in which the Coriolis force balances the pressure gradient and a conservative body force, the velocity does not vary along the rotation axis.

Let $\boldsymbol{\Omega} \in \mathbb{R}^3$ be a constant rotation vector, let $D \subseteq \mathbb{R}^3$ be open, let $\mathbf{u} : D \to \mathbb{R}^3$ be of class $C^1$, and let $p, \Phi \in C^2(D; \mathbb{R})$ be the pressure and the potential of the body force. Assume that:

1. $\nabla \cdot \mathbf{u} = 0$ in $D$;
2. the density is barotropic: there are an open interval $I \subseteq \mathbb{R}$ and a function $F \in C^1(I)$ with $F > 0$ on $I$ such that $p(\mathbf{x}) \in I$ and $\rho(\mathbf{x}) = F(p(\mathbf{x}))$ for every $\mathbf{x} \in D$;
3. the steady balance

    $$
    2\boldsymbol{\Omega} \times \mathbf{u} = -\frac{1}{\rho}\nabla p - \nabla\Phi
    $$

    holds at every point of $D$.

Proudman (1916, Section 2), Taylor (1917, pp. 100–103), Pedlosky (1987, Section 2.8) and Vallis (2017, Section 2.8.1) state that then

$$
D\mathbf{u}(\mathbf{x})\,\boldsymbol{\Omega} = (\boldsymbol{\Omega} \cdot \nabla)\mathbf{u}(\mathbf{x}) = \mathbf{0} \quad \text{for every } \mathbf{x} \in D,
$$

and consequently that $\mathbf{u}$ is constant along every segment parallel to $\boldsymbol{\Omega}$ that lies in $D$: $\mathbf{u}(\mathbf{x} + \tau\boldsymbol{\Omega}) = \mathbf{u}(\mathbf{x})$ for all $\mathbf{x} \in \mathbb{R}^3$ and $\tau \in \mathbb{R}$ such that $\mathbf{x} + s\tau\boldsymbol{\Omega} \in D$ for every $s \in [0, 1]$.

## Remarks

- Pedlosky (1987, Section 2.8) and Vallis (2017, Section 2.8.1) state the rigid-lid consequence: if $\boldsymbol{\Omega} = \Omega\,\mathbf{e}_z$ with $\Omega \neq 0$, $D = \Sigma \times (0, H)$ for an open set $\Sigma \subseteq \mathbb{R}^2$ and $H > 0$, and $\mathbf{u} = (u, v, w)$ extends continuously to the planes $z = 0$ and $z = H$ with $w = 0$ there, then $w \equiv 0$ in $D$ and the horizontal motion $(u, v)$ is independent of $z$.
- Vallis (2017, Section 2.8.1) presents the balance above as the low-Rossby-number limit of the steady rotating Euler equations; the case of constant density $\rho = \rho_0 > 0$ is the case of a constant $F$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Proudman, *On the motion of solids in a liquid possessing vorticity*, Proc. R. Soc. Lond. A 92(642) (1916), 408–424, [DOI:10.1098/rspa.1916.0026](https://doi.org/10.1098/rspa.1916.0026), Section 2 (not read; unverified).
- G. I. Taylor, *Motion of solids in fluids when the flow is not irrotational*, Proc. R. Soc. Lond. A 93(648) (1917), 99–113, [DOI:10.1098/rspa.1917.0007](https://doi.org/10.1098/rspa.1917.0007), pp. 100–103 (not read; unverified).
- J. Pedlosky, *Geophysical Fluid Dynamics*, 2nd ed., Springer (1987), [DOI:10.1007/978-1-4612-4650-3](https://doi.org/10.1007/978-1-4612-4650-3), Section 2.8 (not read; unverified).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417), Section 2.8.1 (not read; unverified).
