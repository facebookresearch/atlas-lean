# Global classical solutions of diffusive model

This page concerns the spatially explicit version of an allelopathic phytoplankton competition model with a fear effect, in which both species diffuse in a bounded habitat with no flux across its boundary. It asks whether solutions starting from nonnegative bounded densities exist for all time as classical solutions.

**Model.** A toxin-producing phytoplankton species $x$ competes with a non-toxic species $y$. The non-toxic species' growth is reduced by fear of the toxic one and by allelopathic toxin release (term $mxy$). In the diffusive version the fear level may vary in space: it is a function $k(s)$ of the point $s$ of a bounded domain $\Omega$, and the densities $x(s,t)$, $y(s,t)$ satisfy, for $t \ge 0$,

$$\partial_t x = d_1 \Delta x + bx(1 - x - cy), \qquad \partial_t y = d_2 \Delta y + y\Big(\frac{1}{1+k(s)x} - y - ax - mxy\Big),$$

where $b$ is the ratio of the intrinsic growth rate of $x$ to that of $y$, $c$ and $a$ are interspecific competition coefficients, $m$ the toxin release rate, all positive, $d_1, d_2 > 0$ diffusion coefficients and $\Delta$ the Laplacian in $s$, with Neumann conditions $\partial_\nu x = \partial_\nu y = 0$ on $\partial\Omega$, $\nu$ the outward normal. The fear function satisfies: $k \in C^1(\Omega)$; $k \ge 0$; and $k$ vanishes identically on no subset of $\Omega$, and on no finite union of subsets, of positive measure. A constant fear level $k > 0$ satisfies these assumptions. Nonnegative bounded initial data are $x(\cdot,0), y(\cdot,0) \in L^\infty(\Omega)$ with $x(\cdot,0) \ge 0$, $y(\cdot,0) \ge 0$. A solution is classical when it is twice continuously differentiable in $s$ and continuously differentiable in $t$ for $t > 0$ and satisfies the equations pointwise, and global when it exists for all $t \ge 0$.

**Theorem.** For the diffusive version on a bounded domain with Neumann conditions and a fear function satisfying these assumptions, solutions with nonnegative bounded initial data are global and classical.

## Sources

- Shangming Chen, Fengde Chen, Vaibhava Srivastava and Rana D. Parshad, "Dynamical Analysis of an Allelopathic Phytoplankton Model with Fear Effect", Qualitative Theory of Dynamical Systems 23 (2024), 189, <https://doi.org/10.1007/s12346-024-01047-3>; numbering as in arXiv:2309.08383: Lemma cl1, under the assumptions (eq:as1) on the fear function $k(x)$ (Section 8).
