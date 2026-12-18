# Dieckmann-Marrow-Law Hopf bifurcation and evolutionary cycling in coevolving predator-prey traits

In coevolving predator–prey traits under the canonical equation of adaptive dynamics, the ratio of evolutionary rates can move the eigenvalues of a singular point across the imaginary axis; in the source's model this produces Red Queen evolutionary cycles.

Let a prey trait $x_1$ and a predator trait $x_2$ evolve by the canonical equation $\dot x_i = k_i(x)\,\partial_ys_i(y; x)\big|_{y = x_i}$, where $s_i(y; x)$ is the invasion fitness of a rare mutant with trait $y$ of species $i$ in the resident community $x = (x_1, x_2)$ at its ecological equilibrium, and $k_i = \tfrac12\mu_i\sigma_i^2\hat n_i(x) > 0$ collects mutation probability, mutational variance and equilibrium density. At a singular point $x^*$ (both selection gradients vanish) let $H$ be the Jacobian there of $x \mapsto \bigl(\partial_ys_1(y; x)|_{y = x_1}, \partial_ys_2(y; x)|_{y = x_2}\bigr)$, and $\kappa = k_1(x^*)/k_2(x^*)$.

**Theorem (Dieckmann, Marrow and Law, 1995).** The linearization of the canonical equation at $x^*$ is $J = \operatorname{diag}(k_1, k_2)H$, with $\det J = k_1k_2\det H$ and $\operatorname{tr}J = k_2(\kappa H_{11} + H_{22})$. If $\det H > 0$ and $H_{11}H_{22} < 0$, then $x^*$ is linearly stable for $\kappa$ on one side of $\kappa_c = -H_{22}/H_{11}$ and linearly unstable on the other, and at $\kappa = \kappa_c$ the eigenvalues of $J$ are

$$
\lambda_{\pm} = \pm\,i\sqrt{k_1k_2\det H},
$$

crossing the imaginary axis with nonzero speed as $\kappa$ varies. This linear crossing alone does not give periodic orbits (an exactly linear trait vector field, such as a linear selection gradient with constant rates $k_i$, has none for $\kappa \ne \kappa_c$ and a centre at $\kappa_c$); in the specific predator–prey model of the source, the crossing is a Hopf bifurcation producing stable evolutionary limit cycles of the traits, in agreement with simulations of the underlying stochastic mutation–selection process.

## Depends on

None.

## Proof depends on

- [Canonical equation of adaptive dynamics](../../../../../Biology/population-dynamics/classification-of-adaptive-dynamics-singular-str/canonical-equation-of-adaptive-dynamics.md)
- [Routh–Hurwitz criterion for 2×2 matrices](../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-hurwitz-iff-trace-neg-and-det-pos.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Invasion fitness of rare mutants in a predator–prey community and the canonical equation of adaptive dynamics.
2. Linearization at a singular point and the trace–determinant analysis of diag(k) H as a function of kappa.
3. The nonlinear Hopf analysis and evolutionary limit cycles in the source's model.

## Sources

- [U. Dieckmann, P. Marrow and R. Law, *Evolutionary cycling in predator-prey interactions: population dynamics and the Red Queen*, J. Theor. Biol. 176 (1995), 91-102](https://doi.org/10.1006/jtbi.1995.0179)
