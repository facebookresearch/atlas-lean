# Quasipositive reaction-diffusion systems have nonnegative local strong solutions

This node covers local existence and nonnegativity for reaction-diffusion systems with quasipositive reaction terms. Let
$\Omega \subset \mathbb{R}^n$, $n \ge 1$, be a bounded domain with smooth boundary, let $m \ge 1$ and $d_1, \dots, d_m > 0$, and let
$f : \mathbb{R}^m \to \mathbb{R}^m$ be locally Lipschitz (every point of $\mathbb{R}^m$ has a neighbourhood on which $f$ is Lipschitz) and
[quasipositive](quasipositive-reaction-terms.md). Let the initial data $u_{1,0}, \dots, u_{m,0} \in L^\infty(\Omega)$ be
nonnegative. Then the system

$$
\partial_t u_i - d_i\,\Delta u_i = f_i(u) \ \text{ in } \Omega \times (0, T), \qquad \nabla u_i \cdot \nu = 0 \ \text{ on } \partial\Omega \times (0, T), \qquad u_i(\cdot, 0) = u_{i,0},
$$

$i = 1, \dots, m$, has a [strong solution](strong-solutions-of-neumann-reaction-diffusion-systems.md) $u = (u_1, \dots, u_m)$ with every
$u_i \ge 0$, on a maximal interval $[0, T_{\max})$ with $0 < T_{\max} \le \infty$. Moreover, if
$\limsup_{t \uparrow T_{\max}} \lVert u_i(\cdot, t) \rVert_{L^\infty(\Omega)} < \infty$ for every $i$, then $T_{\max} = \infty$.

## Remarks

The source's claims beyond the statement above. Morgan and Tang (p. 3107) call local existence of a nonnegative strong
solution under these assumptions classical and refer for it to H. Amann, *Global existence for semilinear parabolic
systems*, J. Reine Angew. Math. 360 (1985) 47-83 (not read; unverified). They describe quasipositivity as preserving nonnegativity: when the
initial concentrations are nonnegative, the solution stays nonnegative as long as it exists (p. 3106).

## Expansion

- Linear diffusion: link generation of a strongly continuous contraction semigroup on $L^2(\Omega)$ by the Neumann Laplacian and preservation of the bounds $0\le h\le 1$ for initial data $h$.
- Local existence: relate bounded mild and strong Neumann solutions for $L^\infty$ data. Clarify the time regularity required of strong solutions for locally Lipschitz reactions.
- Nonnegativity: link scalar Neumann comparison for the modified reaction $f_i(u^+)$, where $u^+=(\max(u_1,0),\dots,\max(u_m,0))$, and uniqueness for the original system. The goal is nonnegativity of every strong solution from nonnegative bounded data. The [weak maximum principle for the heat equation](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/exists-mem-parabolic-boundary-is-max-on.md) uses boundary values rather than normal derivatives.
- Continuation: link the restart of strong solutions with a lifespan uniform on bounded sets of initial data in $L^\infty$.

Global existence for mass-controlled systems, energy coupling and nonisothermal kinetics are separate nodes.

## Depends on

- [Quasipositive reaction terms](quasipositive-reaction-terms.md)
- [Strong solutions of a reaction-diffusion system with homogeneous Neumann conditions](strong-solutions-of-neumann-reaction-diffusion-systems.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): bounded data and continuation norm.
- [Essential supremum](../../../../MeasureTheory/lp-spaces/essential-supremum/ess-sup.md): the $L^\infty$ convention.

## Proof depends on

- [A locally Lipschitz map on a compact set is Lipschitz there](lipschitz-on-compact-sets.md): uniform reaction bounds on boxes.
- [The unit clamp is $1$-Lipschitz](../../../../Probability/markov-chains/dirichlet-forms/lipschitz-with-unit-clamp.md): componentwise cutoff.
- [Lipschitz superposition on $L^p$](lipschitz-superposition-on-lp.md): centred cutoff reaction on $L^2$.
- [Continuity of the Duhamel term](../../../../Analysis/partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/strongly-continuous-semigroups-and-mild-solution/continuous-duhamel.md): mild solution space.
- [Difference estimate for Duhamel terms](../../../../Analysis/partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/strongly-continuous-semigroups-and-mild-solution/norm-duhamel-sub-le.md): short-time contraction.
- [Fixed points of maps contracting on a complete invariant set](../../../../Analysis/fixed-point-theory/banach-contraction-principle/exists-fixed-point-in-complete-invariant-set.md): uniform local existence.
- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md): uniqueness on common intervals.

## Related topics

- [Mass dissipation makes the weighted total mass nonincreasing](mass-dissipation-makes-the-weighted-total-mass-nonincreasing.md): the mass bound for nonnegative strong solutions.

## Sources

- J. Morgan and B. Q. Tang, [*Boundedness for reaction-diffusion systems with Lyapunov functions and intermediate sum conditions*](https://doi.org/10.1088/1361-6544/ab8772), Nonlinearity 33 (2020) 3105-3133, Theorem 2.1, p. 3111, with assumptions (A1) and (A2), p. 3106.
- M. Pierre, *Global existence in reaction-diffusion systems with control of mass: a survey*, Milan Journal of Mathematics 78 (2010) 417-455 (not read; unverified).
