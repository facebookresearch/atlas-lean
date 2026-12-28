# Global solutions of the diffusive allelopathic phytoplankton model

This page concerns the reaction–diffusion version of a competition model of a toxin-producing and a non-toxic phytoplankton species with a fear effect. It asks whether its solutions exist for all time and how they relate to the model without diffusion.

**Model.** A toxin-producing phytoplankton species $x$ competes with a non-toxic species $y$. The non-toxic species' growth is reduced by fear of the toxic one (factor $1/(1+kx)$) and by allelopathic toxin release (term $mxy$). In nondimensional form, with all parameters positive,

$$\frac{dx}{dt} = bx(1 - x - cy), \qquad \frac{dy}{dt} = y\Big(\frac{1}{1+kx} - y - ax - mxy\Big),$$

where $c$ and $a$ are interspecific competition coefficients, $k$ the fear level and $m$ the toxin release rate. Boundary equilibria are $E_0 = (0,0)$, $E_1 = (1,0)$ and $E_2 = (0,1)$. Let $k^* = 1/a - 1$ (so $y$ can invade $E_1$ iff $k < k^*$, i.e. $\frac{1}{1+k} > a$) and note $x$ can invade $E_2$ iff $c < 1$.

**Diffusive model.** On a bounded domain $\Omega$, with diffusion coefficients $d_1, d_2 > 0$ and no-flux (Neumann) boundary conditions, the diffusive version, the source's (32) with constant fear $k(x) \equiv k$, is

$$u_t = d_1\Delta u + bu(1 - u - cv), \qquad v_t = d_2\Delta v + v\Big(\frac{1}{1+ku} - v - au - muv\Big),$$

for the densities $u$ and $v$ of the toxic and non-toxic species, functions of position in $\Omega$ and time $t \ge 0$.

**Theorem.** For the diffusive version on a bounded domain with Neumann conditions, solutions with nonnegative bounded initial data are global and classical, and spatially homogeneous data reproduce the ODE dynamics.

## Depends on

None.

## Proof depends on

None.

## Remarks

For the diffusive model with a spatially varying fear function $k(x)$ the source compares with constant-fear systems to obtain attraction to boundary or interior states. None of these is part of this statement.

## Sources

- Shangming Chen, Fengde Chen, Vaibhava Srivastava and Rana D. Parshad, "Dynamical Analysis of an Allelopathic Phytoplankton Model with Fear Effect", Qualitative Theory of Dynamical Systems 23 (2024), 189, <https://doi.org/10.1007/s12346-024-01047-3>; numbering as in arXiv:2309.08383: the nondimensional model (6), the reaction–diffusion results of Section 8 (Lemmas 3–4, the system (32), Lemmas 5–6 and Theorems 11–12), and Theorems 13–14 (Section 8.1).
