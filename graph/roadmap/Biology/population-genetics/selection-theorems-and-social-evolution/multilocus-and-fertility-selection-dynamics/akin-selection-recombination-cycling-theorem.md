# Akin's selection–recombination cycling theorem

This node covers E. Akin's theorem (1979, 1982, 1983) on the geometry of continuous-time two-locus selection–recombination dynamics and the existence of limit cycles via Hopf bifurcation. On the interior of the gamete simplex $\operatorname{int}(\Delta^3)$ endowed with the Shahshahani Riemannian metric $g_x(u, v) = \sum_{i=1}^4 u_i v_i / x_i$, the continuous-time selection–recombination ODE takes the form

$$
\dot{x}_i = x_i\bigl((Wx)_i - x^{\mathsf T} W x\bigr) - \varepsilon_i\, r\, D(x),
$$

where the gametes are ordered $AB, Ab, aB, ab$, $x = (x_1, x_2, x_3, x_4)$ are their frequencies, $W$ is the symmetric matrix of Malthusian fitnesses of the gamete pairs with $W_{14} = W_{23}$ (no position effect), $r > 0$ is the recombination rate, $\varepsilon_i$ is the recombination sign of gamete $i$ ($\varepsilon_1 = \varepsilon_4 = +1$ for the coupling gametes $AB, ab$ and $\varepsilon_2 = \varepsilon_3 = -1$ for the repulsion gametes $Ab, aB$), and $D(x) = x_1 x_4 - x_2 x_3$ is the linkage disequilibrium. Pure selection ($r = 0$) is the Shahshahani gradient of $\frac{1}{2}\bar{w}(x)$, with $\bar w(x) = x^{\mathsf T} W x$, while pure recombination is a gradient vector field only in the restricted linkage-equilibrium directions. Akin proved that because the selection and recombination vector fields fail to commute and their sum is not a gradient field for generic epistatic viability matrices $W$, there exist open sets of viability matrices $W$ and recombination rates $r > 0$ at which an interior equilibrium undergoes a nondegenerate supercritical Hopf bifurcation, producing asymptotically stable periodic orbits (sustained genetic cycling).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Definition of the Shahshahani Riemannian metric on $\operatorname{int}(\Delta^{n-1})$ and the proof that continuous-time selection $\dot{x}_i = x_i((Wx)_i - x^{\mathsf T}Wx)$ is its gradient flow for $\frac{1}{2}\bar{w}$.
2. Decomposition of the continuous-time two-locus selection–recombination vector field $X_{W,r} = \nabla_S(\frac{1}{2}\bar{w}) + r R$ and non-integrability of $X_{W,r}$.
3. Construction of a two-locus viability family $W(\mu)$ where the Jacobian at an interior equilibrium has a pair of purely imaginary eigenvalues crossing transversely with nonzero first Lyapunov coefficient.
4. Application of the Hopf bifurcation theorem yielding locally asymptotically stable periodic orbits.

## Sources

- E. Akin, *The Geometry of Population Genetics*, Lecture Notes in Biomathematics, Vol. 31, Springer-Verlag, Berlin, 1979.
- E. Akin, "Cycling in simple genetic systems", *Journal of Mathematical Biology* 13 (1982), 305–324.
- E. Akin, *Hopf Bifurcation in the Two Locus Genetic Model*, Memoirs of the American Mathematical Society 44 (1983), no. 284.
