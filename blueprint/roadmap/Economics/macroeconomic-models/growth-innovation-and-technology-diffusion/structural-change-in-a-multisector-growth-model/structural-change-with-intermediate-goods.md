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

    and $A$ grows at the constant rate $\gamma = \gamma_m + \beta\sum_i\phi_i\gamma_i/(1 - \beta)$. In units $\tilde c = cA^{-(1-\beta)/(1-\alpha-\beta)}$, $\tilde k = kA^{-(1-\beta)/(1-\alpha-\beta)}$ the system is autonomous
    with a unique interior rest point. That rest point is an aggregate balanced growth path with growth rate

    $$g = \frac{(1 - \beta)\gamma}{1 - \alpha - \beta} .$$

4. If $\eta = 1$, the employment shares are $n_i = \frac{x_i}{X}\cdot\frac cy + \phi_i\beta$ for $i \ne m$ and $n_m = \frac{x_m}{X}\cdot\frac cy + \phi_m\beta + 1 - \beta - \frac cy$, with $x_i$ and $X$ as in
    [aggregate balanced growth with structural change](aggregate-balanced-growth-with-structural-change.md).

*Proof.*

*Part 1.* Write $F^i = A_iN_i^{1-\alpha-\beta}K_i^\alpha Q_i^\beta$. Equal marginal rates of substitution across sectors give equal $K_i/N_i$ and $Q_i/N_i$, hence $k_i = k$ and $q_i = \Phi$ by the
resource constraints. Equal value marginal products of labour give $p_iA_i = A_m$, and then $y = A_mk^\alpha\Phi^\beta$.

- *Intermediate prices.* The condition for $h_i$ gives $\Phi_i/\Phi_m = p_i$. Euler's theorem for the homogeneous $\Phi$ gives $\Phi = \sum_i\Phi_ih_i = \Phi_mh$.
- *Amount of intermediates.* One unit of good $m$ yields $\Phi_m$ units of the aggregate, whose marginal product in sector $m$ is $\beta A_mk^\alpha\Phi^{\beta-1}$. So $\beta y\Phi_m/\Phi = 1$, that is,
    $h = \beta y$.

*Part 2.* Aggregate accounting gives

$$\dot k = y - c - h - (\delta + \nu)k = h(1 - \beta)/\beta - c - (\delta + \nu)k .$$

Also $\partial F^m/\partial K = \alpha y/k = \alpha h/(\beta k)$. So constant $\dot c/c$ requires
constant $h/k$, and then constant $\dot k/k$ requires constant $c/k$.

- *Relative intermediate spending.* With CES $\Phi$, $\Phi_i/\Phi_m = p_i$ gives $z_i = p_ih_i/h_m = (\phi_i/\phi_m)^\eta(A_m/A_i)^{1-\eta}$, and $h = Zh_m$ with $Z = \sum_iz_i$.
- *Growth of $h$.* Then $\Phi_m = \phi_m^{\eta/(\eta-1)}Z^{1/(\eta-1)}$ and $h = (\beta A_mk^\alpha)^{1/(1-\beta)}\Phi_m^{\beta/(1-\beta)}$, so

    $$(1 - \beta)\frac{\dot h}{h} = \gamma_m + \alpha\frac{\dot k}{k} + \beta\Bigl(\sum_i\frac{z_i}{Z}\gamma_i - \gamma_m\Bigr).$$

- *Necessity.* With $\dot k/k$ and $\dot h/h$ constant, $\bar\gamma_z = \sum_i(z_i/Z)\gamma_i$ must be constant. Since $\dot z_i/z_i = (1 - \eta)(\gamma_m - \gamma_i)$, the weights satisfy
    $\frac{d}{dt}(z_i/Z) = (1 - \eta)(z_i/Z)(\bar\gamma_z - \gamma_i)$. Hence

    $$\dot{\bar\gamma}_z = -(1 - \eta)\sum_i\frac{z_i}{Z}(\gamma_i - \bar\gamma_z)^2,$$

    which is nonzero when $\eta \ne 1$ because the $\gamma_i$ are pairwise distinct and every $z_i > 0$. So $\eta = 1$ is necessary.

- *Sufficiency.* If $\eta = 1$, $z_i = \phi_i/\phi_m$ is constant.

*Part 3.* For $\eta = 1$, $\Phi_m = \phi_m\Phi/h_m$ and $h_i = (\phi_i/\phi_m)h_m/p_i$ give the product formula. Substituting $h$ into $\dot c/c$ and $\dot k/k$ gives the system, and the growth rate
of $A$ follows from $\dot\Phi_m/\Phi_m = \sum_i\phi_i(\gamma_i - \gamma_m)$.

- *Efficiency units.* In the scaled variables,

    $$\frac{\dot{\tilde c}}{\tilde c} = \alpha\tilde k^{(\alpha+\beta-1)/(1-\beta)} - (\delta + \rho + \nu + g),\qquad \dot{\tilde k} = (1 - \beta)\tilde k^{\alpha/(1-\beta)} - \tilde c - (\delta + \nu + g)\tilde k .$$

- *Rest point.* Setting both to zero gives a unique $\tilde k > 0$, since $(\alpha + \beta - 1)/(1 - \beta) < 0$. It also gives

    $$\tilde c = \tilde k\bigl[(1-\beta)\tilde k^{(\alpha+\beta-1)/(1-\beta)} - (\delta + \nu + g)\bigr],$$

    which is positive because
    $(1-\beta)(\delta + \rho + \nu + g)/\alpha > \delta + \nu + g$.

*Part 4.* $p_iF^i = n_iy$ since $k_i = k$ and $q_i = \Phi$. Consumption spending satisfies $p_ic_i = (x_i/X)c$ as in the baseline, and $p_ih_i = \phi_ih = \phi_i\beta y$. So $n_iy = (x_i/X)c + \phi_i\beta y$
for $i \ne m$. For $m$, add $\dot k + (\delta + \nu)k = y - c - \beta y$. $\square$

The source states these results in its Section 4 with the derivation in its Appendix. Part 3's positivity of $\tilde c$ uses $\rho > 0$. The proofs are this page's own.

## Depends on

- [Multisector economy with different TFP growth rates](multisector-economy-with-different-tfp-growth.md)
- [Aggregate balanced growth with structural change](aggregate-balanced-growth-with-structural-change.md)

## Proof depends on

- [Euler's homogeneous function theorem](../../../../Analysis/real-functions/multivariable-calculus/euler-s-identity-for-positively-homogeneous-func/sum-mul-deriv-axis.md)
## Sources

- L. R. Ngai and C. A. Pissarides, "Structural change in a multisector model of growth", *American Economic Review* 97(1):429–443, 2007, <https://doi.org/10.1257/000282807780323460>, Section 4, equations (28)–(31), and the Appendix on intermediate goods.
