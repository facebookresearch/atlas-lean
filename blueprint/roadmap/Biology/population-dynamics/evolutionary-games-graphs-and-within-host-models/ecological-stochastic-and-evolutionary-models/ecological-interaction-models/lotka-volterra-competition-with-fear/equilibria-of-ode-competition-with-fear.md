# Equilibria of ODE competition with fear

This page asks which equilibria the Lotka–Volterra competition ODE has when one competitor, $v$, is fearful of the other, $u$. It also asks under which parameter conditions this system has two positive interior equilibria.

**Model.** Two competitors $u, v \ge 0$ (population densities at time $t$), where $v$ is "fearful" of $u$: fear of level $k \ge 0$ divides the birth term of $v$ by $1 + ku$,

$$\frac{du}{dt} = a_1 u - b_1 u^2 - c_1 uv, \qquad \frac{dv}{dt} = \frac{a_2 v}{1 + ku} - b_2 v^2 - c_2 uv,$$

with positive intrinsic growth rates $a_i$, intraspecific competition $b_i$ and interspecific competition $c_i$ ($i = 1, 2$).

**Interior equilibria.** An interior equilibrium is an equilibrium $(u^*, v^*)$ with $u^* > 0$ and $v^* > 0$. On the $u$-nullcline, $u^* = (a_1 - c_1 v^*)/b_1$. Substituting this into $a_2/(1 + ku^*) - b_2 v^* - c_2 u^* = 0$ eliminates $u$ and gives the quadratic

$$A (v^*)^2 + B v^* + C = 0,$$

with $A = c_1 k (b_1 b_2 - c_1 c_2)$, $B = b_1 (c_1 c_2 - b_1 b_2) - a_1 k (b_1 b_2 - 2 c_1 c_2)$ and $C = b_1 (a_2 b_1 - a_1 c_2) - a_1^2 c_2 k$. Its discriminant is $B^2 - 4AC$.

**Theorem.** The boundary equilibria $(0,0)$, $(a_1/b_1, 0)$ and $(0, a_2/b_2)$ always exist. Interior equilibria are the positive roots $v^*$ of the quadratic above, obtained by eliminating $u$ on the $u$-nullcline $u = (a_1 - c_1 v)/b_1$. Two positive interior equilibria exist when $b_1 b_2 > 2c_1c_2$ and $k < (b_1^2 a_2 - a_1 c_2 b_1)/(a_1^2 c_2)$, provided in addition that the quadratic has positive discriminant and both of its roots lie in $(0, a_1/c_1)$. This extra condition is needed for $u^* > 0$. It is not implied by the two inequalities, which the source supplements with an extra hypothesis.

## Expansion

By bending the $v$-nullcline, fear can create interior equilibria.

## Sources

- Vaibhava Srivastava, Eric M. Takyi and Rana D. Parshad, "The effect of "fear" on two species competition", Mathematical Biosciences and Engineering 20 (2023), 8814–8855, <https://doi.org/10.3934/mbe.2023388>; numbering as in arXiv:2210.10280: Theorem 2.1.
