# Boundary determination of conductivity and normal derivatives

On a bounded smooth ($C^\infty$) domain $\Omega \subset \mathbb{R}^d$ ($d \ge 2$), the Dirichlet-to-Neumann map $\Lambda_\gamma$ uniquely determines the boundary values and all derivatives $\partial^\alpha \gamma|_{\partial\Omega}$ of any strictly positive conductivity $\gamma \in C^\infty(\overline{\Omega})$.

**Theorem (Kohn–Vogelius, 1984; Sylvester–Uhlmann, 1988).** Let $d \ge 2$, let $\Omega \subset \mathbb{R}^d$ be a nonempty bounded connected open domain with $C^\infty$ boundary, and let $\gamma_1, \gamma_2 \in C^\infty(\overline{\Omega})$ be strictly positive real-valued conductivities. If $\Lambda_{\gamma_1} = \Lambda_{\gamma_2}$, then

$$
\partial^\alpha \gamma_1|_{\partial\Omega} = \partial^\alpha \gamma_2|_{\partial\Omega} \qquad \text{for every multi-index } \alpha \in \mathbb{N}^d
$$

(in particular, $\gamma_1|_{\partial\Omega} = \gamma_2|_{\partial\Omega}$ and $(\partial_\nu \gamma_1)|_{\partial\Omega} = (\partial_\nu \gamma_2)|_{\partial\Omega}$; moreover, if $\gamma_1$ and $\gamma_2$ are real-analytic on $\overline{\Omega}$, then $\gamma_1 = \gamma_2$ throughout $\Omega$).

## Expansion

- Existence of localized solutions with Kohn–Vogelius oscillatory boundary traces or of Alessandrini's singular Green solutions, with leading asymptotics in Alessandrini's identity that determine $\gamma_1-\gamma_2$ and $\partial_\nu(\gamma_1-\gamma_2)$ on $\partial\Omega$.
- The full pseudodifferential symbol of $\Lambda_\gamma$ in smooth boundary charts and the determination of the normal Taylor jet $(\partial_\nu^k\gamma|_{\partial\Omega})_{k\ge 0}$ from its homogeneous terms (Sylvester–Uhlmann 1988).

## Depends on

- [Weak Dirichlet-to-Neumann map for electrical impedance tomography](dirichlet-to-neumann-map.md)
- [Alessandrini's identity for conductivity Dirichlet-to-Neumann maps](alessandrini-identity.md)
- [$C^\infty$ boundary regularity of open sets in $\mathbb{R}^d$](../../../../function-spaces/sobolev-spaces-and-variational-foundations/ck-and-holder-boundary-regularity-on-rn.md)
- [Mixed partial derivatives indexed by multi-indices](../../../../function-spaces/sobolev-embedding-theorem/mixed-deriv.md)
- [Analyticity at a point of a normed space](../../../../calculus-in-normed-spaces/analytic-maps/analytic-maps-on-normed-spaces/a-convergent-local-multilinear-expansion.md)

## Proof depends on

- [Alessandrini's identity for conductivity Dirichlet-to-Neumann maps](alessandrini-identity.md)
- [Weak solvability and the $H^1$ estimate for the conductivity Dirichlet problem](conductivity-equation-dirichlet-problem.md)
- [Higher boundary regularity for elliptic equations with zero Dirichlet data](../../weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/higher-elliptic-sobolev-regularity.md)
- [Pseudodifferential operators on smooth manifolds and their invariant principal symbols](../../../../operator-theory/elliptic-pseudodifferential-operators/pseudodifferential-operators-on-manifolds.md)
- [Uniqueness of the homogeneous terms of a classical symbol](../../../../operator-theory/pseudodifferential-calculus/polyhomogeneous-classical-symbols.md)
- [Symbol expansion for the composition of pseudodifferential operators](../../../../operator-theory/pseudodifferential-calculus/composition-symbol-expansion.md)
- [Identity principle for analytic maps on preconnected sets](../../../../complex-analysis/analytic-function-spaces/analytic-continuation-and-monodromy/identity-principle-for-analytic-functions.md)

## Sources

- R. Kohn and M. Vogelius, [*Determining conductivity by boundary measurements*](https://doi.org/10.1002/cpa.3160370302), Comm. Pure Appl. Math. 37(3) (1984), 289–298.
- J. Sylvester and G. Uhlmann, [*Inverse boundary value problems at the boundary—continuous dependence*](https://doi.org/10.1002/cpa.3160410205), Comm. Pure Appl. Math. 41(2) (1988), 197–219.
- G. Alessandrini, [*Singular solutions of elliptic equations and the determination of conductivity by boundary measurements*](https://doi.org/10.1016/0022-0396(90)90078-4), J. Differential Equations 84(2) (1990), 252–272.
