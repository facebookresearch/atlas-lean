# Structural change with intermediate goods

Modify the [multisector economy with different TFP growth rates](multisector-economy-with-different-tfp-growth.md) by intermediate inputs. Sector $i$ produces
$F^i = A_in_ik_i^\alpha q_i^\beta$ with $\alpha, \beta > 0$ and $\alpha + \beta < 1$, where $q_i$ is intermediate input per worker. The output of each consumption sector $i \ne m$ is $c_i + h_i$,
and manufacturing output is $c_m + h_m + \dot k + (\delta + \nu)k$. The intermediates combine into

$$\Phi(h_1, \dots, h_m) = \Bigl(\sum_{i=1}^m\phi_ih_i^{(\eta-1)/\eta}\Bigr)^{\eta/(\eta-1)},\qquad \eta > 0,\ \phi_i > 0,\ \sum_i\phi_i = 1,$$

and the planner also chooses $h_i$ and $q_i$ subject to $\sum_in_iq_i = \Phi$. Let the TFP growth rates $\gamma_i$ be constant and pairwise distinct. Let $\theta = 1$, so that the planner's
Euler condition reads $\dot c/c = \partial F^m/\partial K - (\delta + \rho + \nu)$. Let $p_i$ be prices in manufacturing units, $y = \sum_ip_iF^i$, $c = \sum_ip_ic_i$ and $h = \sum_ip_ih_i$.

1. Static efficiency gives $k_i = k$, $q_i = \Phi$, $p_i = A_m/A_i$, $y = A_mk^\alpha\Phi^\beta$ and $h = \beta y$.
2. Constant growth of $c$ and of $k$ requires constant growth of $h$. This holds if and only if $\eta = 1$.
3. If $\eta = 1$, then $\Phi_m$, the marginal product of good $m$ in $\Phi$, is $\prod_i(\phi_iA_i/A_m)^{\phi_i}$. With $A = [A_m(\beta\Phi_m)^\beta]^{1/(1-\beta)}$,

    $$\frac{\dot c}{c} = \alpha Ak^{(\alpha+\beta-1)/(1-\beta)} - (\delta + \rho + \nu),\qquad \frac{\dot k}{k} = (1 - \beta)Ak^{(\alpha+\beta-1)/(1-\beta)} - \frac ck - (\delta + \nu),$$

    and $A$ grows at the constant rate $\gamma = \gamma_m + \beta\sum_i\phi_i\gamma_i/(1 - \beta)$. In units $\tilde c = cA^{-(1-\beta)/(1-\alpha-\beta)}$, $\tilde k = kA^{-(1-\beta)/(1-\alpha-\beta)}$ the system is autonomous.
    The page assumes $\rho + \delta + \nu + g > 0$, with $g$ as below; then the system has a unique interior rest point, and that rest point is an aggregate balanced growth path with growth rate

    $$g = \frac{(1 - \beta)\gamma}{1 - \alpha - \beta} .$$

4. If $\eta = 1$, the employment shares are $n_i = \frac{x_i}{X}\cdot\frac cy + \phi_i\beta$ for $i \ne m$ and $n_m = \frac{x_m}{X}\cdot\frac cy + \phi_m\beta + 1 - \beta - \frac cy$, with $x_i$ and $X$ as in
    [aggregate balanced growth with structural change](aggregate-balanced-growth-with-structural-change.md).

The source states these results in its Section 4 with the derivation in its Appendix.

## Depends on

- [Multisector economy with different TFP growth rates](multisector-economy-with-different-tfp-growth.md)
- [Aggregate balanced growth with structural change](aggregate-balanced-growth-with-structural-change.md)

## Proof depends on

- [Euler's homogeneous function theorem](../../../../Analysis/real-functions/multivariable-calculus/euler-s-identity-for-positively-homogeneous-func/sum-mul-deriv-axis.md)
## Sources

- L. R. Ngai and C. A. Pissarides, "Structural change in a multisector model of growth", *American Economic Review* 97(1):429–443, 2007, <https://doi.org/10.1257/000282807780323460>, Section 4, equations (28)–(31), and the Appendix on intermediate goods.
