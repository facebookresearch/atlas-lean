# Krogh's tissue cylinder oxygen diffusion theorem (Krogh–Erlang equation)

This node covers A. Krogh and A. K. Erlang's foundational microvascular oxygen-transport theorem (1919) for steady radial diffusion and metabolic consumption in striated muscle and parenchymal tissue. Model a capillary of radius $r_c > 0$ supplying a coaxial cylindrical sleeve of respiring tissue of outer radius $R > r_c$ with Krogh oxygen permeability $K = D\alpha > 0$ (diffusivity times solubility), uniform zero-order metabolic oxygen consumption rate $M > 0$, capillary wall oxygen partial pressure $p(r_c) = p_c > 0$, and zero radial flux at the outer tissue boundary $\partial_r p(R) = 0$. Solving the steady-state axisymmetric diffusion–consumption ODE

$$
\frac{K}{r}\,\frac{d}{dr}\!\left(r\,\frac{dp}{dr}\right) = M \qquad (r_c < r < R)
$$

yields the unique exact Krogh–Erlang radial partial-pressure distribution:

$$
p(r) = p_c - \frac{M}{4 K}\left(2 R^2 \ln\!\left(\frac{r}{r_c}\right) - \bigl(r^2 - r_c^2\bigr)\right) \qquad (r_c \le r \le R),
$$

which is strictly decreasing in $r$, attains its minimum at the outer boundary $r = R$ (the lethal corner), and determines the exact critical anoxic capillary spacing $R_{\max}$ (where $p(R_{\max}) = 0$) as the unique root of $2 R^2 \ln(R/r_c) - (R^2 - r_c^2) = 4 K p_c / M$.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Boundary-value formulation of the steady radial diffusion–consumption ODE $\frac{K}{r}(r p')' = M$ on $[r_c, R]$ with $p(r_c) = p_c$ and $p'(R) = 0$.
2. Exact integration proving uniqueness and closed form of the Krogh–Erlang formula $p(r) = p_c - \frac{M}{4K}(2 R^2 \ln(r/r_c) - (r^2 - r_c^2))$.
3. Monotonicity of $p(r)$ and existence/uniqueness of the critical anoxic tissue radius $R_{\max} > r_c$ beyond which hypoxic necrosis occurs (plus axial coupling to hemoglobin oxygen dissociation along capillary length $z$).

## Sources

- A. Krogh, "The number and distribution of capillaries in muscles with calculations of the oxygen pressure head necessary for supplying the tissue", *Journal of Physiology* 52 (1919), 409–415.
- A. S. Popel, "Theory of oxygen transport to tissue", *Critical Reviews in Biomedical Engineering* 17 (1989), 257–321.
