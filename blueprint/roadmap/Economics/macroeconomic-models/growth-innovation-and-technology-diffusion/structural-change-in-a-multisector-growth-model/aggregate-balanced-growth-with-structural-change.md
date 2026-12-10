# Aggregate balanced growth with structural change

In the [multisector economy with different TFP growth rates](multisector-economy-with-different-tfp-growth.md), suppose that the TFP
growth rates $\gamma_1, \dots, \gamma_m$ are constants, that $F(K, N) = K^\alpha N^{1-\alpha}$ with $0 < \alpha < 1$ (a [Cobb–Douglas production function](../../../producer-theory/cobb-douglas-cost-function/cobb-douglas.md)), and that
$\varepsilon \ne 1$. Write

$$x_i = \Bigl(\frac{\omega_i}{\omega_m}\Bigr)^{\varepsilon}\Bigl(\frac{A_m}{A_i}\Bigr)^{1-\varepsilon},\qquad X = \sum_{i=1}^m x_i,\qquad \bar\gamma = \sum_{i=1}^m \frac{x_i}{X}\gamma_i ,$$

so that $x_i = p_ic_i/(p_mc_m)$ is spending on good $i$ relative to the manufacturing good and $\bar\gamma$ is a spending-weighted average
TFP growth rate. Call a path efficient if it satisfies static efficiency and the planner's Euler condition
$-\dot v_m/v_m = \partial F^m/\partial K - (\delta + \rho + \nu)$, where $v_m = \partial v/\partial c_m$.

1. Along an efficient path, aggregate consumption $c$ and capital $k$ satisfy

    $$\frac{\dot k}{k} = A_mk^{\alpha-1} - \frac{c}{k} - (\delta + \nu),\qquad \theta\,\frac{\dot c}{c} = (\theta - 1)(\gamma_m - \bar\gamma) + \alpha A_mk^{\alpha-1} - (\delta + \rho + \nu).$$

2. The spending-weighted average TFP growth rate changes as

    $$\dot{\bar\gamma} = -(1 - \varepsilon)\sum_{i=1}^m \frac{x_i}{X}(\gamma_i - \bar\gamma)^2 .$$

    So unless all the $\gamma_i$ are equal, $\bar\gamma$ is strictly decreasing if $\varepsilon < 1$ and strictly increasing if $\varepsilon > 1$.

3. Call a positive solution $(c, k)$ of the two equations in part 1 an aggregate balanced growth path if $c$, $k$ and $y = A_mk^\alpha$
   grow at a common constant rate; that rate is then $g_m = \gamma_m/(1 - \alpha)$. The page assumes $\rho + \delta + \nu + g_m > 0$ (the source states no such condition). An
   aggregate balanced growth path with structural change exists if and only if $\theta = 1$ and $\gamma_i \ne \gamma_m$ for some
   $i \in \{1, \dots, m - 1\}$.

## Depends on

- [Multisector economy with different TFP growth rates](multisector-economy-with-different-tfp-growth.md)
- [Cobb–Douglas production function](../../../producer-theory/cobb-douglas-cost-function/cobb-douglas.md)

## Proof depends on

- [Direction of structural change](direction-of-structural-change.md)
- [Euler's homogeneous function theorem](../../../../Analysis/real-functions/multivariable-calculus/euler-s-identity-for-positively-homogeneous-func/sum-mul-deriv-axis.md)
## Sources

- L. R. Ngai and C. A. Pissarides, "Structural change in a multisector model of growth", *American Economic Review* 97(1):429–443, 2007, <https://doi.org/10.1257/000282807780323460>:
    - Section 3: Propositions 3 and 4 and equations (21)–(25) of the accepted manuscript;
    - Appendix: proofs of Proposition 3 and Lemma A3.
