# Anderson–Chaplain chemotaxis–haptotaxis model of angiogenesis

The nondimensional Anderson–Chaplain model of angiogenesis couples the density of endothelial tip cells to a tumour angiogenic factor and to fibronectin in the extracellular matrix. The page defines what it means for a triple of fields to satisfy the model; it does not claim that solutions exist.

**Setting.** Let $d \in \{1, 2\}$ and let $\Omega$ be a nonempty bounded open subset of $\mathbb{R}^d$ (see [Space](space.md)). A *parent vessel* and a *tumour* are distinct points of the boundary of $\Omega$. The boundary carries normal data $\nu$: unit vectors $\nu(x)$ at the boundary points $x$ whose inner product with every vector $v$ of the positive tangent cone of the closure of $\Omega$ at $x$ is at most $0$; at a smooth boundary point this is the outward unit normal, and at a corner it allows any choice from the outward normal cone. The parameters $D, \chi, \alpha, \rho, \beta, \gamma, \eta$ are positive. The initial profiles $n_0, c_0, f_0 : \mathbb{R}^d \to \mathbb{R}$ are nonnegative on the closure of $\Omega$, and:

- $n_0$ attains its maximum over the closure of $\Omega$ at the parent vessel, and $n_0(\text{tumour}) < n_0(\text{parent vessel})$;
- $c_0$ attains its maximum over the closure of $\Omega$ at the tumour, and $c_0(\text{parent vessel}) < c_0(\text{tumour})$;
- either $f_0$ is constant on the closure of $\Omega$, or $f_0$ attains its maximum over the closure of $\Omega$ at the parent vessel.

**Definition.** A triple of [fields](field.md) $(n, c, f)$, the density of endothelial tip cells, the concentration of tumour angiogenic factor (TAF) and the concentration of extracellular fibronectin, each a function of space and time, *satisfies the model* if and only if:

1. $n, c, f \ge 0$ at every point of the closure of $\Omega$ for all $t \ge 0$;
2. for every $t \ge 0$ the functions $n(\cdot, t)$, $c(\cdot, t)$, $f(\cdot, t)$ are $C^2$ at every point of the closure of $\Omega$;
3. at every point of the closure of $\Omega$ each of $n$, $c$, $f$ is continuous in time at $t = 0$ from the right;
4. for all $t > 0$ and $x \in \Omega$,

$$\frac{\partial n}{\partial t} = D \nabla^2 n - \nabla \cdot \bigl(\chi(c)\, n \nabla c\bigr) - \nabla \cdot \bigl(\rho\, n \nabla f\bigr), \qquad \frac{\partial f}{\partial t} = \beta n - \gamma n f, \qquad \frac{\partial c}{\partial t} = -\eta n c,$$

with chemotactic sensitivity $\chi(c) = \chi / (1 + \alpha c)$, where $\nabla \cdot$ is the [divergence](spatial-divergence.md) of the spatial vector field at time $t$;
5. for all $t > 0$ and every boundary point $x$, $\nu(x) \cdot \bigl(D\nabla n - \chi(c)\, n \nabla c - \rho\, n \nabla f\bigr) = 0$;
6. $n(\cdot, 0) = n_0$, $c(\cdot, 0) = c_0$ and $f(\cdot, 0) = f_0$ on the closure of $\Omega$.

The terms of the $n$-equation are random motility, chemotaxis up TAF gradients with a sensitivity $\chi / (1 + \alpha c)$ that decreases as receptors saturate, and haptotaxis up fibronectin gradients. Fibronectin is produced at rate $\beta n$ and bound or degraded at rate $\gamma n f$; TAF is consumed at rate $\eta n c$. TAF has no diffusion term: an initially established TAF profile is assumed and diffusion during migration is neglected, which is a modelling assumption about the equations.

## Sources

- A. R. A. Anderson and M. A. J. Chaplain, "Continuous and discrete mathematical models of tumor-induced angiogenesis", Bulletin of Mathematical Biology 60 (1998), <https://doi.org/10.1006/bulm.1998.0042>.
- J. A. Flegg, S. N. Menon, H. M. Byrne et al., "A current perspective on wound healing and tumour-induced angiogenesis", Bulletin of Mathematical Biology (2020), Section 3, <https://doi.org/10.1007/s11538-020-00696-0>.
