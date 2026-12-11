# Boundary determination of conductivity and normal derivatives

On a bounded smooth ($C^\infty$) domain $\Omega \subset \mathbb{R}^d$ ($d \ge 2$), the Dirichlet-to-Neumann map $\Lambda_\gamma$ uniquely determines the boundary values and all derivatives $\partial^\alpha \gamma|_{\partial\Omega}$ of any strictly positive conductivity $\gamma \in C^\infty(\overline{\Omega})$.

**Theorem (Kohn–Vogelius, 1984; Sylvester–Uhlmann, 1988).** Let $d \ge 2$, let $\Omega \subset \mathbb{R}^d$ be a nonempty bounded connected open domain with $C^\infty$ boundary, and let $\gamma_1, \gamma_2 \in C^\infty(\overline{\Omega})$ be strictly positive real-valued conductivities. If $\Lambda_{\gamma_1} = \Lambda_{\gamma_2}$, then

$$
\partial^\alpha \gamma_1|_{\partial\Omega} = \partial^\alpha \gamma_2|_{\partial\Omega} \qquad \text{for every multi-index } \alpha \in \mathbb{N}^d
$$

(in particular, $\gamma_1|_{\partial\Omega} = \gamma_2|_{\partial\Omega}$ and $(\partial_\nu \gamma_1)|_{\partial\Omega} = (\partial_\nu \gamma_2)|_{\partial\Omega}$; moreover, if $\gamma_1$ and $\gamma_2$ are real-analytic on $\overline{\Omega}$, then $\gamma_1 = \gamma_2$ throughout $\Omega$).

## Expansion

Decompose boundary determination into two modular steps: (1) construction of singular/localized boundary solutions (Kohn–Vogelius oscillatory boundary traces or Alessandrini singular Green solutions) whose leading asymptotics in Alessandrini's identity extract $\gamma_1|_{\partial\Omega} = \gamma_2|_{\partial\Omega}$ and $(\partial_\nu \gamma_1)|_{\partial\Omega} = (\partial_\nu \gamma_2)|_{\partial\Omega}$; and (2) the pseudodifferential full-symbol calculus for $\Lambda_\gamma$ on smooth boundaries (Sylvester–Uhlmann 1988) recovering the complete normal Taylor jet $(\partial_\nu^k \gamma)|_{\partial\Omega}$ inductively for all $k \ge 0$.

## Depends on

- [Weak Dirichlet-to-Neumann map for electrical impedance tomography](dirichlet-to-neumann-map.md)
- [Alessandrini's identity for conductivity Dirichlet-to-Neumann maps](alessandrini-identity.md)

## Proof depends on

- [Alessandrini's identity for conductivity Dirichlet-to-Neumann maps](alessandrini-identity.md)

## Sources

- R. Kohn and M. Vogelius, [*Determining conductivity by boundary measurements*](https://doi.org/10.1002/cpa.3160370302), Comm. Pure Appl. Math. 37(3) (1984), 289–298.
- J. Sylvester and G. Uhlmann, [*Inverse boundary value problems at the boundary—continuous dependence*](https://doi.org/10.1002/cpa.3160410205), Comm. Pure Appl. Math. 41(2) (1988), 197–219.
- G. Alessandrini, [*Singular solutions of elliptic equations and the determination of conductivity by boundary measurements*](https://doi.org/10.1016/0022-0396(90)90078-4), J. Differential Equations 84(2) (1990), 252–272.
