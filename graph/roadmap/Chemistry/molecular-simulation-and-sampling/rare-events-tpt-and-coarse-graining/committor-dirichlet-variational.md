# Variational Characterization of the Committor

For reversible overdamped Langevin dynamics the committor is the unique minimizer of the weighted Dirichlet energy among functions equal to $0$ on $A$ and $1$ on $B$, the minimum equals $\beta k_{AB}$, and so every trial function gives an upper bound on the reaction rate.

Keep the setting of [Transition Path Theory: Committor Equation, Reactive Current and Rate](tpt-committor-reactive-rate.md): $V$ confining, $\rho=Z^{-1}e^{-\beta V}$ a probability density, $A,B$ disjoint nonempty compact sets with smooth boundaries, $q_+$ the committor extended by $0$ on $A$ and $1$ on $B$, and $k_{AB}=\beta^{-1}\int_\Omega|\nabla q_+|^2\rho dx$. Let

$$
\mathcal H=\left\lbrace q\in H^1_{\mathrm{loc}}(\mathbb R^d):\ \int_{\mathbb R^d}|\nabla q|^2\rho dx<\infty,\ q=0\text{ a.e. on }A,\ q=1\text{ a.e. on }B\right\rbrace ,\qquad I[q]=\int_{\mathbb R^d}|\nabla q|^2\rho dx .
$$

Then $q_+\in\mathcal H$, $q_+$ is the unique minimizer of $I$ on $\mathcal H$ (up to equality almost everywhere), and

$$
\min_{q\in\mathcal H}I[q]=I[q_+]=\beta k_{AB}.
$$

Consequently $k_{AB}\le\beta^{-1}I[q]$ for every $q\in\mathcal H$, with equality if and only if $q=q_+$ almost everywhere. The Euler-Lagrange equation of $I$ on $\mathcal H$ is $\nabla\cdot(\rho\nabla q)=0$ in $\Omega$, which is equivalent to $Lq=0$.

## Context

The variational principle turns the committor equation into a convex minimization problem, which underlies variational and machine-learning estimates of committors and upper bounds on reaction rates. The minimum is the capacity of the pair of sets, linking transition path theory with potential theory of metastability.

## Depends on

- [Transition Path Theory: Committor Equation, Reactive Current and Rate](tpt-committor-reactive-rate.md)

## Proof depends on

- [Transition Path Theory: Committor Equation, Reactive Current and Rate](tpt-committor-reactive-rate.md)

## Expansion

The admissible set $\mathcal H$ is a nonempty closed affine subset of the weighted space with seminorm $I^{1/2}$; it contains a smooth function equal to $1$ near $B$ and supported in a small neighbourhood of $B$, and it contains $q_+$ because $I[q_+]=\beta k_{AB}<\infty$. For $q\in\mathcal H$ write $q=q_++h$ with $h=0$ on $A\cup B$; then $I[q]=I[q_+]+2\int\rho\nabla q_+\cdot\nabla h+I[h]$, and the cross term vanishes by integration by parts against $\nabla\cdot(\rho\nabla q_+)=0$ in $\Omega$, with a cutoff argument at infinity. Hence $I[q]\ge I[q_+]$ with equality iff $\nabla h=0$ a.e., and since every connected component of $\Omega$ has boundary in $\partial A\cup\partial B$ where $h$ has zero trace, $h=0$. The value $I[q_+]=\beta k_{AB}$ is the rate formula of the parent page. Prerequisites: weighted Sobolev spaces with traces, density of compactly supported test functions in the weighted energy space, and the cutoff estimate at infinity.

## Sources

- W. E, E. Vanden-Eijnden, Towards a theory of transition paths, J. Stat. Phys. 123 (2006) 503-523. [doi:10.1007/s10955-005-9003-9](https://doi.org/10.1007/s10955-005-9003-9)
- E. Vanden-Eijnden, Transition path theory, in Computer Simulations in Condensed Matter Systems Vol. 1, Lecture Notes in Physics 703, Springer (2006) 453-493. [doi:10.1007/3-540-35273-2_13](https://doi.org/10.1007/3-540-35273-2_13)
