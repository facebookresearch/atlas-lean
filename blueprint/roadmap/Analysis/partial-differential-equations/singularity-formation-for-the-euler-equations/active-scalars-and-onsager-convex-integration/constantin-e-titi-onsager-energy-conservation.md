# Constantin–E–Titi energy conservation above the Onsager $1/3$ threshold

Every weak solution of the three-dimensional periodic incompressible Euler equations with Besov or Hölder regularity strictly exceeding $1/3$ conserves total kinetic energy, establishing the rigid half of Onsager's conjecture.

**Theorem (Constantin–E–Titi).** Let $T > 0$, let $\alpha > 1/3$, and let $u \in L^3([0, T]; B^\alpha_{3,\infty}(\mathbb{T}^3; \mathbb{R}^3))$ (in particular, any Hölder continuous weak solution $u \in C^0([0, T]; C^\alpha(\mathbb{T}^3; \mathbb{R}^3))$ with $\alpha > 1/3$) be a distributional weak solution of the three-dimensional incompressible Euler equations on $\mathbb{T}^3 \times [0, T]$:

$$
\partial_t u + \operatorname{div}(u \otimes u) + \nabla p = 0, \qquad \operatorname{div} u = 0.
$$

Then the total kinetic energy

$$
E(t) := \frac{1}{2} \int_{\mathbb{T}^3} |u(x, t)|^2 \, dx
$$

is constant for almost every $t \in [0, T]$ (and for every $t \in [0, T]$ when $u \in C^0([0, T]; L^2(\mathbb{T}^3))$).

The proof mollifies the weak Euler equation at scale $\varepsilon > 0$ using a smooth symmetric kernel $\varphi_\varepsilon$, expresses the mollified energy flux via the Constantin–E–Titi commutator identity $r_\varepsilon(u, u) := (u \otimes u)_\varepsilon - u_\varepsilon \otimes u_\varepsilon$, and bounds $\left|\int r_\varepsilon(u, u) : \nabla u_\varepsilon \, dx\right| \lesssim \varepsilon^{3\alpha - 1} \|u\|_{B^\alpha_{3,\infty}}^3 \to 0$ as $\varepsilon \to 0^+$ because $3\alpha - 1 > 0$.

## Depends on

- [Local solutions of the incompressible Euler equations](../is-local-euler-equation-solution.md)
- [Hölder continuity](../holder.md)

## Proof depends on

- [Local solutions of the incompressible Euler equations](../is-local-euler-equation-solution.md)
- [Hölder continuity](../holder.md)

## Sources

- P. Constantin, W. E, and E. S. Titi, *Onsager's conjecture on the energy conservation for solutions of Euler's equation*, Commun. Math. Phys. 165(1) (1994), 207–209, Theorem (p. 208), [DOI:10.1007/bf02099744](https://doi.org/10.1007/bf02099744).
- L. Onsager, *Statistical hydrodynamics*, Nuovo Cimento (9) 6(Suppl. 2) (1949), 279–287, [DOI:10.1007/bf02780991](https://doi.org/10.1007/bf02780991).
