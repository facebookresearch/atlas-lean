# Mathieu reduction for cylindrical Faraday modes

Use the [linearised gravity-wave problem](linearised-water-wave-problem.md) for an inviscid incompressible liquid in irrotational motion, without surface tension. Take the horizontal domain to be the open unit disk $D\subset\mathbb R^2$, with impermeable side wall, and the depth to be $H>0$. Work in the frame of the vertically oscillating cylinder. In the dynamic condition at the undisturbed surface $z=0$, replace gravity $g>0$ by $g-\alpha\cos(\Omega t)$, with acceleration amplitude $\alpha\ge 0$, angular frequency $\Omega>0$ and time $t\in\mathbb R$.

Let $X\in C^2(\overline D;\mathbb R)$ be nonzero with $-\Delta X=k^2X$ in $D$ and $\partial_\nu X=0$ on its boundary. Here $k>0$, $\Delta$ is the horizontal Laplacian and $\nu$ the outward unit normal. Suppose a classical solution has elevation $\eta$ and velocity potential $\phi$ of the form

$$
\eta(x,t)=A(t)X(x),\qquad
\phi(x,z,t)=B(t)X(x)\frac{\cosh(k(z+H))}{\cosh(kH)},
$$

where $x\in\overline D$, $-H\le z\le0$ and $A,B\in C^1(\mathbb R;\mathbb R)$. Height $z$ increases upwards from the bed at $-H$.

Then $A$ is twice continuously differentiable and satisfies the Mathieu equation

$$
A''(t)+\omega_0^2\left(1-\frac{\alpha}{g}\cos(\Omega t)\right)A(t)=0,
\qquad \omega_0=\sqrt{gk\tanh(kH)}.
$$

Conversely, fix the same $X$ and $k$. For any real $C^2$ solution $A$ of this equation on $\mathbb R$, set

$$
B(t)=\frac{A'(t)}{k\tanh(kH)}.
$$

The displayed fields $\eta$ and $\phi$ then solve the linearised problem classically.

## Depends on

- [Linearised water-wave problem over a flat bed](linearised-water-wave-problem.md)

## Proof depends on

None.

## Sources

- S. Qadeer, [*Simulating Nonlinear Faraday Waves on a Cylinder*](https://escholarship.org/uc/item/1wz8p91n), PhD dissertation, University of California, Berkeley, 2018, §3.1, pp. 22–23, (3.1)–(3.3) and wall conditions; §4.1, p. 45, (4.1)–(4.3); §4.4, pp. 52–53, (4.23)–(4.26) and the amplitude system before (4.26). We set the viscosity to zero, use $H,k,\Omega$ for $h,a_{mn},\omega$ and specify the horizontal mode by its Neumann eigenproblem. The reconstruction uses the first amplitude equation on p. 53 solved for $B$. The regularity describes classical modes, not arbitrary initial data.
