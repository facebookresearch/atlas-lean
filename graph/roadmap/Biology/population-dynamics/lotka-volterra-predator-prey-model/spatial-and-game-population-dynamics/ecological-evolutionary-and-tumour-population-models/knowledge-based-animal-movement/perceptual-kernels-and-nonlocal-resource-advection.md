# Perceptual kernels and nonlocal resource-perception advection

An animal that moves up the gradient of a resource it perceives through a detection kernel obeys an advection–diffusion equation whose advective potential is the kernel-weighted average of the resource. The page defines when a family of data is a model of this kind; it claims no existence or uniqueness of solutions.

**Model data.** The [data](model-data.md) are a domain $\Omega \subseteq \mathbb{R}$, a perceptual range $R \ge 0$, a diffusivity $d$, an attraction strength $\gamma$, a kernel family $g(r, z)$ with range $r$ and displacement $z$, a resource density $m(x,t)$, a population density $u(x,t)$, a perceived resource $h(x,t)$, a general potential $a(x,t)$ and its perceived potential $b(x,t)$, all as functions of space and time.

**Definition.** The data form a *nonlocal perceived-potential advection–diffusion model* if and only if:

1. $\Omega$ is open, $R > 0$, $d \ge 0$ and $\gamma > 0$;
2. (*perceptual kernels*) for every range $r > 0$ the function $g(r, \cdot)$ is nonnegative, symmetric ($g(r,-z) = g(r,z)$), integrable over $\Omega$ with $\int_\Omega g(r,z)\,dz = 1$, and non-increasing in distance from the origin ($|z| \le |w|$ implies $g(r,w) \le g(r,z)$);
3. (*concentration*) for every bounded continuous $f : \mathbb{R} \to \mathbb{R}$, $\int_\Omega g(r,z) f(z)\,dz \to f(0)$ as $r \to 0^+$;
4. for every time $t \ge 0$: $m$ and $u$ are nonnegative on $\Omega$, $u(\cdot,t)$ is integrable over $\Omega$, and for every $x \in \Omega$ the functions $y \mapsto m(y,t)\,g(R, x-y)$ and $y \mapsto a(y,t)\,g(R, x-y)$ are integrable over $\Omega$ with $h(x,t) = \int_\Omega m(y,t)\, g(R, x-y)\,dy, \qquad b(x,t) = \int_\Omega a(y,t)\, g(R, x-y)\,dy$;
5. for every $t > 0$ and every interior point $x$ of $\Omega$, the functions $u(\cdot,t)$, $\partial_x u(\cdot,t)$, $b(\cdot,t)$ and $u(\cdot,t)\,\partial_x b(\cdot,t)$ are differentiable at $x$, and $u(x,\cdot)$ is differentiable at $t$ with $\partial_t u = d\,\partial_{xx}u - \gamma\,\partial_x\big(u\,\partial_x b\big)$;
6. (*no flux*) for every $t > 0$ and every boundary point $x$ of $\Omega$, the derivatives $\partial_x u$ and $\partial_x b$ at $x$ within the closure of $\Omega$ (one-sided at an endpoint of an interval) exist and $d\,\partial_x u - \gamma\, u\, \partial_x b = 0$ at $x$;
7. $\int_\Omega u(x,0)\,dx = 1$, and $\int_\Omega u(x,t)\,dx = \int_\Omega u(x,0)\,dx$ for every $t > 0$.

The *resource model* is the instance $a = m$, $b = h$: if the data with $a = m$ and $b = h$ form a model, then for $t > 0$ the equation $\partial_t u = d\,\partial_{xx}u - \gamma\,\partial_x(u\,\partial_x h)$ holds at the interior points and $d\,\partial_x u - \gamma\,u\,\partial_x h = 0$ at the boundary points. The population drifts up the gradient of the perceived potential $b$, in particular of the perceived resource $h$.

## Remarks

The source's claims beyond the statement above.

- Section 2.1, after Equation (2.2), on the kernels of the [top-hat](top-hat-kernel.md), [Gaussian](gaussian-kernel.md) and [exponential](exponential-kernel.md) forms: "In [16], the authors consider an unbounded, one dimensional spatial domain $\Omega = \mathbb{R}$ with the following possible perceptual kernels:" (Equation (2.3)).
- Section 2.1, after its conditions i)–iv) on a perceptual kernel (symmetry about the origin, unit integral over $\Omega$, $\lim_{R\to 0^+} g(x) = \delta(x)$, and non-increase from the origin): "All kernels introduced in (2.3) satisfy these conditions."

## Sources

- H. Wang and Y. Salmaniw, "Open problems in PDE models for knowledge-based animal movement via nonlocal perception and cognitive mapping", Journal of Mathematical Biology (2023), Section 2.1, Equations (2.2)–(2.5), Section 3.1, Equations (3.1)–(3.7), Section 5.2.1, <https://doi.org/10.1007/s00285-023-01905-9>. The text read is arXiv:2201.09150v3 (18 March 2023); the locators and quotations are its numbering and text.
