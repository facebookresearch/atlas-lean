# Fear permits interior–boundary bistability

This page asks which kind of bistability the Lotka–Volterra competition ODE with fear can show when it has two positive interior equilibria. It compares this with the classical fear-free model.

**Model.** Two competitors $u, v \ge 0$ (population densities at time $t$), where $v$ is "fearful" of $u$: fear of level $k \ge 0$ divides the birth term of $v$ by $1 + ku$,

$$\frac{du}{dt} = a_1 u - b_1 u^2 - c_1 uv, \qquad \frac{dv}{dt} = \frac{a_2 v}{1 + ku} - b_2 v^2 - c_2 uv,$$

with positive intrinsic growth rates $a_i$, intraspecific competition $b_i$ and interspecific competition $c_i$ ($i = 1, 2$). The classical model is the case $k = 0$.

**Definitions.** The boundary equilibria are $(0,0)$, $(a_1/b_1, 0)$ and $(0, a_2/b_2)$. An interior equilibrium is an equilibrium $(u^*, v^*)$ with $u^* > 0$ and $v^* > 0$. Here $u^* = (a_1 - c_1 v^*)/b_1$, and $v^*$ is a root of $A (v^*)^2 + B v^* + C = 0$, with $A = c_1 k (b_1 b_2 - c_1 c_2)$, $B = b_1 (c_1 c_2 - b_1 b_2) - a_1 k (b_1 b_2 - 2 c_1 c_2)$ and $C = b_1 (a_2 b_1 - a_1 c_2) - a_1^2 c_2 k$. Bistability between two equilibria means that both attract solutions, and which one a solution approaches depends on its positive initial data.

**Lemma.** Suppose two positive interior equilibria exist, that is, $b_1 b_2 > 2c_1c_2$, $k < (b_1^2 a_2 - a_1 c_2 b_1)/(a_1^2 c_2)$, the quadratic has positive discriminant $B^2 - 4AC$, and both of its roots lie in $(0, a_1/c_1)$. Hence, unlike the classical model, fear permits bistability between an interior equilibrium and a boundary equilibrium.

## Expansion

Fear can create interior equilibria and a saddle-node bifurcation in $a_1$, where the classical model only has exclusion or coexistence.

## Sources

- Vaibhava Srivastava, Eric M. Takyi and Rana D. Parshad, "The effect of "fear" on two species competition", Mathematical Biosciences and Engineering 20 (2023), 8814–8855, <https://doi.org/10.3934/mbe.2023388>; numbering as in arXiv:2210.10280: the lemma following Theorem 2.1.
