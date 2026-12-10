# Two-sector economy with different capital intensities

Final output combines two intermediate goods with constant elasticity of substitution $\varepsilon \in (0, \infty)$, where the CES form is defined (the source's
Leontief limit $\varepsilon = 0$ is not covered here), and weight $\gamma \in (0, 1)$,

$$Y = [\gamma Y_1^{(\varepsilon-1)/\varepsilon} + (1-\gamma)Y_2^{(\varepsilon-1)/\varepsilon}]^{\varepsilon/(\varepsilon-1)} ,$$

with final-good price normalized to one,

$$1 = [\gamma^\varepsilon p_1^{1-\varepsilon} + (1-\gamma)^\varepsilon p_2^{1-\varepsilon}]^{1/(1-\varepsilon)} .$$

The intermediates are produced competitively with [Cobb–Douglas](../../../producer-theory/cobb-douglas-cost-function/cobb-douglas.md) technologies,
$Y_1 = M_1L_1^{\alpha_1}K_1^{1-\alpha_1}$ and $Y_2 = M_2L_2^{\alpha_2}K_2^{1-\alpha_2}$ with $\Delta = \alpha_1 - \alpha_2 > 0$ (sector 1 more labour-intensive),
$\dot M_i/M_i = m_i > 0$, and market clearing $K_1 + K_2 \le K$, $L_1 + L_2 \le L$. Population grows at rate $n \ge 0$, capital depreciates at rate $\delta \ge 0$,
and $\dot K + \delta K + C \le Y$. The *static equilibrium* at given $(K, L, M_1, M_2)$ allocates factors to maximize $Y$, equalizing marginal
products across sectors; it is the static part of the planner's problem.

## Depends on

- [Cobb–Douglas production function](../../../producer-theory/cobb-douglas-cost-function/cobb-douglas.md)

## Proof depends on

None.

## Sources

- D. Acemoglu and V. Guerrieri, "Capital deepening and nonbalanced economic growth", *Journal of Political Economy* 116(3):467–498, 2008, <https://doi.org/10.1086/589523>, Section II.A–II.C: equations (4)–(14).
