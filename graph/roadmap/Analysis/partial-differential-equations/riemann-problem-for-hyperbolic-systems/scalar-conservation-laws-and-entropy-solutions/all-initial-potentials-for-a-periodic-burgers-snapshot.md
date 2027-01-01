# All initial potentials for a periodic Burgers snapshot

Fix a period $L>0$ and a terminal time $T>0$. For real periodic Lipschitz initial potential $F$ write

$$
 (S_tF)(x)=\min_{y\in\mathbb R}\left(F(y)+\frac{(x-y)^2}{2t}\right),\quad t>0.
$$

Here and below take periodic lifts to the real line. The spatial derivative of $S_tF$ is the canonical time slice of the periodic entropy solution of $u_t+(u^2/2)_x=0$ with mean-zero initial velocity $F'$, that is, its value at time $t$ for the representative of that solution which is continuous in $t>0$ with values in $L^1_{\mathrm{loc}}$. A prescribed periodic Lipschitz terminal potential $U$ is of the form $S_TF$, for some initial potential $F$ as above (an *ancestor* of $U$), **if and only if** $U''\le1/T$ in distributions. Equivalently, $H(x)=x^2/2-TU(x)$ must be convex. In that case the pointwise least ancestor is

$$
 F_*(y)=\max_{x\in\mathbb R}\left(U(x)-\frac{(x-y)^2}{2T}\right).
$$

When $H$ is convex, at every point where $U$ is differentiable define its forced initial label $y(x)=x-TU'(x)$, and let $K$ be the closure in $\mathbb R$ of all these labels. Then **all** initial potentials producing $U$ exactly are

$$
 F=F_*+h,\qquad h\ \text{periodic Lipschitz},\quad h\ge0,\quad h|_K=0.
$$

Explicitly, the complement of $K$ is the disjoint union of the open intervals

$$
 I_x=(x-TU'_-(x),\ x-TU'_+(x))
$$

at terminal shocks, meaning points where the left slope $U'_-(x)$ strictly exceeds the right slope $U'_+(x)$. Throughout the closure of $I_x$, $F_*(y)=U(x)-(x-y)^2/(2T)$. The endpoints are forced; only the interiors admit nonnegative changes, subject to the stated global Lipschitz condition. An interval can cross the chosen period cut. A reachable $U$ has a unique ancestor exactly when it is differentiable everywhere. If only the terminal **velocity** is prescribed, use any periodic primitive of it; additive constants of initial potentials are then immaterial.

## Depends on

- [Kružkov entropy solution of a multidimensional scalar conservation law](kruzkov-entropy-solution.md)
- [The Hopf–Lax formula](../../viscosity-solutions-of-hamilton-jacobi-equations/hopf-lax-is-viscosity-solution.md)

## Proof depends on

- [Fundamental solution of the heat equation](../../parabolic-equations/heat-equation/heat-kernel.md)
- [Fourier series of a square-integrable function converge in L²](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md)
- [Global existence of Kružkov entropy solutions via vanishing viscosity](existence-of-kruzkov-entropy-solutions-vanishing-viscosity.md)
- [Standard Friedrichs mollifier on Euclidean space](../../../function-spaces/sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md)
- [Fenchel–Moreau theorem](../../../convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-moreau.md)
- [Subdifferential of a convex function](../../../convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md)
- [Lipschitz functions are the absolutely continuous functions with bounded derivative](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/lipschitz-functions/lipschitz-with-iff-absolutely-continuous.md)

## Expansion

A good expansion links pages for:

- Reachability and the least Hopf–Lax ancestor of a periodic snapshot.
- Contact points and the parabolic fillings between the two feet of a shock.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=361), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §12.1, (12.1.6), printed pp. 351–352, for the conservation form of the equation. The main result is derived here.
