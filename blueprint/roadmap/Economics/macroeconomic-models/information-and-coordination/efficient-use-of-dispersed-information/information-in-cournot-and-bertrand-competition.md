# Information in Cournot and Bertrand competition

Two industry games, read as [quadratic economies with dispersed information](quadratic-economy-with-dispersed-information.md), with welfare
identified with expected total profits. $\kappa$, $\kappa^*$, $\alpha$, $\alpha^*$ and $\varphi$ are as in
[social value of information when the complete-information equilibrium is inefficient](social-value-of-information-when-complete-information-equilibrium-is-inefficient.md).

1. *Cournot.* Firms face inverse demand $p = a_0 + a_1\theta - a_2q - a_3Q$ and cost $c_1q + c_2q^2$, with all coefficients positive. Here $k = q$ and $K = Q$, and

    $$U = (a_0 - c_1 + a_1\theta - a_3K)k - mk^2,\qquad m = a_2 + c_2 .$$

    Then $\alpha = -\frac{a_3}{2m} < 0$, $\alpha^* = 2\alpha < \alpha$ and $\varphi = \frac{\alpha}{1 - 2\alpha} \in (-\tfrac12, 0)$.

    - If $\alpha > -1$, expected profits strictly increase with accuracy for all $(\sigma, \delta)$. If $\alpha < -1$, the sign of the effect of accuracy changes as $\delta$ varies.
    - For $-2 < \alpha < 0$, expected profits strictly decrease with commonality for all $(\sigma, \delta)$.

2. *Bertrand.* Firms face demand $q = b_0 + b_1\theta' - b_2p + b_3P$ with $0 < b_3 < b_2$ and cost $c_1q + c_2q^2$. Normalize $b_2 = 1$, and set $k = p - c_1$,
    $K = P - c_1$, $b = b_3 \in (0, 1)$, $c = c_2 > 0$, and let $\theta$ be the affine transform of $\theta'$ that absorbs the constants. Then

    $$U = (\theta - k + bK)k - c(\theta - k + bK)^2,$$

    with $\alpha = \frac{b(1 + 2c)}{2(1 + c)} \in (0, 1)$, $\alpha^* = \frac{b(1 + 2c - cb)}{1 + c} > \alpha$ and

    $$\varphi = \frac{b}{2(1 - b)\bigl(1 + c(1 - b)\bigr)(1 + 2c)} > 0 .$$

    Expected profits increase with accuracy and with commonality for all $(\sigma, \delta)$, hence with the precision of public information.

*Proof.*

*Cournot.*

- *Derivatives.* $U_{kk} = -2m$, $U_{kK} = -a_3$ and $U_{KK} = U_{\sigma\sigma} = 0$. So $\alpha = -a_3/(2m)$, $W_{KK} = -2m - 2a_3$, $W_{\sigma\sigma} = -2m$ and $\alpha^* = -a_3/m = 2\alpha$.
- *Slopes.* $\kappa_1 = a_1/(2m + a_3)$ and $\kappa_1^* = a_1/(2m + 2a_3)$. So $\varphi = -a_3/(2m + 2a_3) = \alpha/(1 - 2\alpha)$, using $a_3 = -2\alpha m$.
- *Accuracy.* Accuracy raises welfare at a given $\delta$ exactly when $g(\delta) > 0$ (part 2 of that page), where $g$ is affine with $g(1) = (1 - 2\alpha)(2\varphi + 1) = 1$ and

$$g(0) = (1 - \alpha)\bigl[2(1 - 2\alpha)\varphi + 1 - \alpha\bigr] = (1 - \alpha)(1 + \alpha).$$

So $g > 0$ on $(0, 1)$ if $\alpha \ge -1$, while $g(\delta) < 0$ for small $\delta$ if $\alpha < -1$.

- *Commonality.* With $\alpha < 0$, the thresholds are $R_0 = \frac{\alpha - 2}{2(1 - 2\alpha)}$ and $R_1 = -\frac{2 - 3\alpha}{2(1 - 2\alpha)}$. Hence
    $\varphi - R_0 = \frac{\alpha + 2}{2(1 - 2\alpha)} > 0$ for $\alpha > -2$, and $\varphi - R_1 = \frac{2 - \alpha}{2(1 - 2\alpha)} > 0$.

*Bertrand.*

- *Derivatives.* $U_{kk} = -2(1 + c)$, $U_{kK} = b(1 + 2c)$, $U_{KK} = -2cb^2$ and $U_{\sigma\sigma} = 0$, which give $\alpha$ and $\alpha^*$.
- *Comparison.*

    $$\alpha^* - \alpha = \frac{b}{1 + c}\bigl[\tfrac12(1 + 2c) - cb\bigr] > 0$$

    because $b < 1$.

- *Slopes.* With $u = 1 - b$, $\kappa_1 = (1 + 2c)/(u(1 + 2c) + 1)$ and $\kappa_1^* = (1 + 2cu)/(2u(1 + cu))$. The numerator minus the denominator of
    $\kappa_1^*/\kappa_1$ equals $1 - u = b$, which gives $\varphi$.

- *Accuracy.* $\varphi > 0 > \bar\varphi'$.
- *Commonality.* For $\alpha^* > \alpha > 0$, $R_0 < 0$ because $\alpha^2 < \alpha < \alpha^*$, and $R_1 < 0$ because $(1 - \alpha^*)(1 - 2\alpha) < (1 - \alpha)^2$. So $\varphi > \max\{R_0, R_1\}$.
- *Public precision* raises both. $\square$

The source states these settings in Section 6.5 with its Corollaries 10 and 11. Its statements on the precisions of private and public information in Cournot, and of private information in Bertrand, are not stated here. The proofs are this page's own.

## Depends on

- [Social value of information when the complete-information equilibrium is inefficient](social-value-of-information-when-complete-information-equilibrium-is-inefficient.md)

## Proof depends on

None.

## Sources

- G.-M. Angeletos and A. Pavan, "Efficient use of information and social value of information", *Econometrica* 75(4):1103–1142, 2007, <https://doi.org/10.1111/j.1468-0262.2007.00783.x>, Section 6.5, Corollaries 10 and 11 and footnote 19 (printed pp.1128–1129), and the Appendix proofs (printed pp.1140–1141).
