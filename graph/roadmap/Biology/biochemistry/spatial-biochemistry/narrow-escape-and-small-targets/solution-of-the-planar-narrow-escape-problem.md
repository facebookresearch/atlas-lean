# Solution of the planar narrow escape problem

Let $\Omega\subset\mathbb{R}^2$ be a bounded domain with smooth boundary and positive area $|\Omega|$.
Fix a constant $D>0$ and an integer $N\ge 1$. Take $N$ pairwise disjoint boundary arcs of positive length
as the absorbing windows. Write $\partial\Omega_a$ for their union, $\partial\Omega_r$ for the remaining
reflecting boundary and $E$ for the set of window endpoints.

**Definition.** A real function $v$ on $\overline\Omega$ solves the mixed Dirichlet–Neumann problem for
narrow escape exactly when it belongs to the solution class specified below and satisfies

$$
\begin{aligned}
\Delta v &= -1/D &&\text{in }\Omega,\\
v &= 0 &&\text{on }\partial\Omega_a,\\
\partial_n v &= 0 &&\text{on }\partial\Omega_r\setminus E.
\end{aligned}
$$

Here $\Delta$ is the planar Laplacian. As an additional solution-class restriction, take
$v\in C^2(\Omega)\cap C(\overline\Omega)$ with first derivatives extending continuously to the reflecting
boundary locally away from $E$. At such a boundary point, $\partial_n v$ is the scalar product of the
interior limit of $\nabla v$ with the outward unit normal $n$.

## Context

The source studies narrow-window asymptotics, including the regime of well-separated windows of lengths
$\varepsilon l_j$ for $j=1,\ldots,N$, with fixed $l_j>0$ and $\varepsilon\to 0^+$. That separation describes an
asymptotic regime, not an additional restriction on the mixed boundary-value problem defined above.

## Depends on

- [Smooth bounded domain](../../../../Analysis/partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/is-smooth-bounded-domain.md)
- [Planar Laplacian](../../../pattern-formation/chemotaxis-alignment-and-wavetrains/keller-segel-critical-mass-and-blow-up/laplacian.md)
- [Planar gradient](../../../pattern-formation/chemotaxis-alignment-and-wavetrains/keller-segel-critical-mass-and-blow-up/grad.md)
- [Outward unit normal](../../../population-dynamics/structured-population-models-and-demography/matrix-population-models/spatial-and-managed-populations/fitness-gradient-dispersal-of-two-species/has-outward-normal.md)

## Proof depends on

None.

## Sources

- S. Pillay, M. J. Ward, A. Peirce and T. Kolokolnikov, "An asymptotic analysis of the mean first passage time for narrow escape problems: Part I: Two-dimensional domains", *Multiscale Modeling & Simulation* 8(3) (2010), 803–835, <https://doi.org/10.1137/090752511>. Published version: Section 1, Eqs. (1.1)–(1.2), journal pages 803–804, including the well-separated-window regime described after (1.1).
