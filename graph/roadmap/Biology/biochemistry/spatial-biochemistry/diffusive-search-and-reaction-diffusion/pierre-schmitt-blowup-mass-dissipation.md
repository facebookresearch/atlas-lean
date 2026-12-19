# Pierre-Schmitt theorem: reaction-diffusion systems preserving positivity and dissipating mass can blow up in finite time

Reaction-diffusion systems that preserve nonnegativity and do not increase total mass can still blow up in finite time, so mass control alone does not guarantee global classical solutions.

Consider $u_t-d_1\Delta u=f(u,v)$, $v_t-d_2\Delta v=g(u,v)$ on a bounded domain $\Omega\subset\mathbb R^N$ with homogeneous Neumann or Dirichlet conditions as in the source, where $f,g$ are locally Lipschitz, quasi-positive ($f(0,v)\ge0$, $g(u,0)\ge0$ for $u,v\ge0$) and satisfy $f+g\le0$, so that solutions stay nonnegative and $\int(u+v)$ is nonincreasing.

**Theorem (Pierre and Schmitt, 1997).** Under the hypotheses above, there exist such nonlinearities $f,g$ of polynomial type, diffusion coefficients $d_1\ne d_2$, a dimension $N$ and smooth nonnegative initial data for which the classical solution blows up in $L^\infty(\Omega)$ in finite time:

$$
\exists\,T^{*}<\infty:\qquad \limsup_{t\uparrow T^{*}}\bigl(\|u(t)\|_{L^{\infty}(\Omega)}+\|v(t)\|_{L^{\infty}(\Omega)}\bigr)=\infty,\qquad \int_\Omega(u+v)(t)\le\int_\Omega(u_0+v_0).
$$

Blow-up uses high-degree nonlinearities and unequal diffusion; global existence is restored under additional structure, such as at most quadratic growth, triangular (intermediate-sum) conditions, or equal diffusion coefficients.

## Depends on

None.

## Proof depends on

- [Weak maximum principle for second-order uniformly parabolic operators](../../../../Analysis/partial-differential-equations/weak-solutions-of-parabolic-equations/parabolic-galerkin-regularity-and-semigroups/weak-maximum-principle-for-parabolic-operators.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Reaction-diffusion systems with positivity preservation and mass dissipation.
2. Construction of polynomial nonlinearities and parameters.
3. Comparison and self-similar arguments showing finite-time blow-up (positivity by the maximum principle).
4. Contrast with global-existence results under extra structure.

## Sources

- [M. Pierre and D. Schmitt, *Blowup in reaction-diffusion systems with dissipation of mass*, SIAM Journal on Mathematical Analysis 28(2) (1997), 259-269.](https://doi.org/10.1137/S0036141095295437)
