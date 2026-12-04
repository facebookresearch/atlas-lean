# Null convergence condition

**Definition.** A spacetime satisfies the null convergence condition if its Ricci tensor is nonnegative on every null vector.

Let $(M, g, T)$ be a [spacetime](spacetime.md) with [Levi-Civita connection](levi-civita-connection-of-a-lorentzian-metric.md) $\nabla$, Riemann curvature $R(X, Y) Z = \nabla_X \nabla_Y Z - \nabla_Y \nabla_X Z - \nabla_{[X, Y]} Z$ and Ricci tensor $\operatorname{Ric}_p(v, w) = \operatorname{tr}(z \mapsto R(z, v) w)$ on $T_p M$, the [Ricci contraction of the curvature expression](../../../Geometry/riemannian-geometry/curvature-of-riemannian-manifolds/extend-ricci.md) of $\nabla$. $M$ satisfies the null convergence condition if

$$
\operatorname{Ric}(k, k) \ge 0 \quad \text{for every null vector } k.
$$

## Depends on

- [Levi-Civita connection of a Lorentzian metric](levi-civita-connection-of-a-lorentzian-metric.md)
- [Ricci contraction of the curvature expression](../../../Geometry/riemannian-geometry/curvature-of-riemannian-manifolds/extend-ricci.md)

## Proof depends on

None.

## Remarks

Under the Einstein equations $\operatorname{Ric} - \tfrac12 R g + \Lambda g = 8\pi \mathcal{T}$, with or without a cosmological constant, $\operatorname{Ric}(k, k) = 8\pi \mathcal{T}(k, k)$ for null $k$, so the condition is equivalent to the null energy condition $\mathcal{T}(k, k) \ge 0$. It is the curvature input of [focusing](../black-holes-and-singularities/null-congruence-focusing.md).

## Sources

- G. J. Galloway, "Notes on Lorentzian causality", lecture notes, ESI-EMS-IAMP Summer School on Mathematical Relativity, Vienna, 2014, Subsection 1.5 (the Riemann curvature, eq. (1.12), the Ricci tensor by contraction, the Einstein equations and the null energy condition, eq. (1.13)), Proposition 6.4 and Section 7 ($\operatorname{Ric}(X, X) \ge 0$ for null $X$). https://www.math.miami.edu/~galloway/vienna-course-notes.pdf
- J. M. M. Senovilla and D. Garfinkle, "The 1965 Penrose singularity theorem", Classical and Quantum Gravity 32 (2015), 124008; arXiv:1410.5226v2, Section 3, eq. (6) (the convergence condition, for null vectors the null convergence condition). https://doi.org/10.1088/0264-9381/32/12/124008
