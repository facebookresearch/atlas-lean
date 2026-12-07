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
   grow at a common constant rate; that rate is then $g_m = \gamma_m/(1 - \alpha)$. Suppose $\rho + \delta + \nu + g_m > 0$. An
   aggregate balanced growth path with structural change exists if and only if $\theta = 1$ and $\gamma_i \ne \gamma_m$ for some
   $i \in \{1, \dots, m - 1\}$.

*Proof.* Part 1: static efficiency gives $k_i = k$ and $p_i/p_m = A_m/A_i$, so $F^m = A_mn_mk^\alpha$ and
$\sum_{i \ne m} A_mn_ik^\alpha = \sum_{i \ne m}(p_i/p_m)c_i$; with $n_m = 1 - \sum_{i \ne m} n_i$ the capital equation becomes
$\dot k = A_mk^\alpha - c - (\delta + \nu)k$. Since $\phi$ is homogeneous of degree one and $\phi_i/\phi_m = p_i/p_m$, $\phi = \phi_mc$, and
$\phi_m = \omega_m(\phi/c_m)^{1/\varepsilon}$ with $c = c_mX$ gives $\phi_m = \omega_m^{\varepsilon/(\varepsilon-1)}X^{1/(\varepsilon-1)}$, so
$v_m = \phi^{-\theta}\phi_m = \phi_m^{1-\theta}c^{-\theta}$. As $\dot x_i/x_i = (1 - \varepsilon)(\gamma_m - \gamma_i)$, $\dot X/X = (1 - \varepsilon)(\gamma_m - \bar\gamma)$
and $-\dot v_m/v_m = \theta\dot c/c + (1 - \theta)(\gamma_m - \bar\gamma)$; with $\partial F^m/\partial K = \alpha A_mk^{\alpha-1}$ this is the second equation.

Part 2:

$$\dot{\bar\gamma} = \sum_i (\dot x_i/X)\gamma_i - \bar\gamma\,\dot X/X = (1 - \varepsilon)\bigl(\bar\gamma^2 - \sum_i (x_i/X)\gamma_i^2\bigr) ,$$

which is the
stated sum; every $x_i > 0$, so the sum vanishes only if every $\gamma_i = \bar\gamma$.

Part 3: on a path where $c$, $k$ and $y$ grow at a common rate, $y/k = A_mk^{\alpha-1}$ is constant, so that rate is $g_m$, and the second
equation makes $(\theta - 1)(\gamma_m - \bar\gamma)$ constant. Since $\dot c/c = \dot y/y$ and $\varepsilon \ne 1$, part 3 of
[Direction of structural change](direction-of-structural-change.md) says structural change occurs exactly when $\gamma_i \ne \gamma_m$ for
some $i < m$. In that case the $\gamma_i$ are not all equal, $\bar\gamma$ is strictly monotone by part 2, and the constancy forces
$\theta = 1$. Conversely, let $\theta = 1$ and put $\hat k = (\alpha/(\rho + \delta + \nu + g_m))^{1/(1-\alpha)}$ and
$\hat c = \hat k^\alpha - (g_m + \delta + \nu)\hat k$, which is positive:

$$\hat c/\hat k^\alpha = [\rho + (1 - \alpha)(g_m + \delta + \nu)]/(\rho + \delta + \nu + g_m) ,$$

whose numerator is positive: if
$g_m + \delta + \nu \ge 0$ because $\rho > 0$, and otherwise because it exceeds $\rho + \delta + \nu + g_m > 0$. Then $k = \hat kA_m^{1/(1-\alpha)}$ and
$c = \hat cA_m^{1/(1-\alpha)}$ solve both equations, since $A_mk^{\alpha-1} = \hat k^{\alpha-1}$ makes each right-hand side equal to $g_m$,
and $y = \hat k^\alpha A_m^{1/(1-\alpha)}$ also grows at $g_m$. With the statically efficient sectoral allocation this is an efficient path,
because each step of part 1 is an equivalence given static efficiency, and structural change occurs along it by the same part 3. $\square$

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
