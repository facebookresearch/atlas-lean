# Constantin–E–Titi energy conservation above the Onsager 1/3 threshold

Every weak solution of the three-dimensional periodic incompressible Euler equations belonging to $L^3([0, T]; B^\alpha_{3,\infty}(\mathbb{T}^3)) \cap C([0, T]; L^2(\mathbb{T}^3))$ with $\alpha > 1/3$ conserves total kinetic energy for all $t \in [0, T)$.

**Theorem (Constantin–E–Titi).** Let $T > 0$, let $\alpha > 1/3$, and let $u \in L^3([0, T]; B^\alpha_{3,\infty}(\mathbb{T}^3; \mathbb{R}^3)) \cap C([0, T]; L^2(\mathbb{T}^3; \mathbb{R}^3))$ be a distributional weak solution of the three-dimensional incompressible Euler equations on the periodic box $\mathbb{T}^3 = [0, 1]^3$ (with $\nabla \cdot u = 0$ weakly). Then the total kinetic energy

$$
E(t) := \frac{1}{2} \int_{\mathbb{T}^3} |u(x, t)|^2 \, dx
$$

is conserved: $E(t) = E(0)$ for every $t \in [0, T)$.

*Formalization note.* The Lean statement represents $u$ by its unit-periodic lift on $\mathbb{R}^3$, integrates over $[0,1]^3$ with Lebesgue measure, and assumes joint almost-everywhere strong measurability on $[0,T]\times[0,1]^3$. Besov regularity uses the inhomogeneous finite-difference convention: for some integer $m$ exceeding $\alpha$, the spatial $L^3$ norm and the supremum over nonzero shifts $h$ of length at most 1 of $\|\Delta_h^m u(t,\cdot)\|_{L^3}/|h|^\alpha$ have a common measurable $L^3([0,T])$ time majorant. Spatial $L^2$ membership holds at every time, with strong $L^2$ continuity on the closed interval $[0,T]$. Weak divergence freedom is tested against smooth periodic scalar functions and the weak momentum balance against smooth periodic divergence-free vector fields, both with compact time support inside $(0,T)$, so pressure is eliminated.

## Sources

- P. Constantin, W. E, and E. S. Titi, *Onsager's conjecture on the energy conservation for solutions of Euler's equation*, Commun. Math. Phys. 165(1) (1994), 207–209, Theorem, [DOI:10.1007/bf02099744](https://doi.org/10.1007/bf02099744).
