# Welfare and information in competitive, investment and beauty-contest economies

Three [quadratic economies with dispersed information](quadratic-economy-with-dispersed-information.md). In each, $\kappa$, $\kappa^*$, $\alpha$, $\alpha^*$ and
$\varphi = (\kappa^*_1 - \kappa_1)/\kappa_1$ are as in
[social value of information when the complete-information equilibrium is inefficient](social-value-of-information-when-complete-information-equilibrium-is-inefficient.md),
and welfare is ex ante utility in the linear equilibrium.

1. *Competitive economy.* Households consume two goods with utility $\theta q_1 - bq_1^2/2 + q_2$ ($b > 0$) and produce good 1 at cost $k^2/2$ before
    $\theta$ is known. Markets clear after $\theta$ is revealed, at price $p = \theta - bK$. This is the payoff

    $$U(k, K, \sigma, \theta) = (\theta - bK)k - \tfrac12k^2 + \tfrac b2K^2 + e .$$

    Then $\kappa = \kappa^* = \theta/(1 + b)$ and $\alpha = \alpha^* = -b < 0$. The equilibrium is efficient, and welfare increases with the precision of both private
    and public information.

2. *Investment complementarities.* $U = \bigl((1 - a)\theta + aK\bigr)k - \tfrac12k^2$ with $a \in (0, \tfrac12)$. Then $\kappa = \theta$,
    $\kappa^* = \frac{1 - a}{1 - 2a}\theta$, $\varphi = \frac{a}{1 - 2a} > 0$, $\alpha = a$ and $\alpha^* = 2a$. Welfare increases with accuracy and with commonality for all
    information structures, hence with the precision of public information.

3. *Beauty contest.* $U = -(1 - r)(k - \theta)^2 - r(k - K)^2 + r\sigma^2$ with $r \in (0, 1)$. Then $\kappa = \kappa^* = \theta$, $\alpha = r$ and $\alpha^* = 0$. Welfare can decrease with the precision $p_z = \sigma_z^{-2}$ of public information: for some
    information structures it strictly decreases in $p_z$. Whenever welfare decreases with $p_z$, it decreases with commonality.

*Proof.* In each case the derivatives of $U$ are read off directly.

*Part 1.* $U_{kk} = -1$, $U_{kK} = -b$, $U_{KK} = b$, $U_{\sigma\sigma} = 0$ and $U_{k\theta} = 1$. So $\alpha = -b$, $W_{KK} = -1 - b$, $W_{\sigma\sigma} = -1$ and $\alpha^* = -b$.
$U_k(\kappa, \kappa, 0, \theta) = \theta - (1 + b)\kappa$, and $W_K = U_k + U_K$ with $U_K(K, K) = 0$, so both allocations are $\theta/(1 + b)$. The conclusion is that of
[efficiency of equilibrium under dispersed information](efficiency-iff-efficient-target-and-coordination.md).

*Part 2.* $U_{kk} = -1$, $U_{kK} = a$ and $U_{KK} = U_{\sigma\sigma} = 0$, so $\alpha = a$, $W_{KK} = 2a - 1 < 0$, $W_{\sigma\sigma} = -1$ and $\alpha^* = 2a$. Also
$U_k = (1 - a)\theta + aK - k$ and $W_K = (1 - a)\theta - (1 - 2a)K$, which give $\kappa$ and $\kappa^*$.

- *Accuracy.* $\varphi > 0 > \bar\varphi'$, so welfare increases with accuracy.
- *Commonality.* The thresholds are $R_0 = \frac{a - 2}{2(1 - 2a)} < 0$ and $R_1 = \frac{3a - 2}{2(1 - 2a)} < 0$, so $\varphi > \max\{R_0, R_1\}$ and welfare increases with
    commonality.

- *Public precision* raises both accuracy and commonality.

*Part 3.* $U_{kk} = -2$, $U_{kK} = 2r$, $U_{KK} = -2r$ and $U_{\sigma\sigma} = 2r$. So $\alpha = r$, $W_{KK} = W_{\sigma\sigma} = -2(1 - r)$ and $\alpha^* = 0$; also $\kappa = \kappa^* = \theta$.
By [social value of information when the equilibrium is efficient on average](social-value-of-information-when-equilibrium-is-efficient-on-average.md),
the loss is proportional to

$$\sigma^2\,\frac{\delta + (1 - r)^2(1 - \delta)}{(1 - r + r\delta)^2} = \frac{p_z + (1 - r)^2p_x}{\bigl((1 - r)p_x + p_z\bigr)^2} .$$

With $p_x = \sigma_x^{-2}$, its derivative in $p_z$ has the sign of $(1 - r)(2r - 1)p_x - p_z$, which is positive for $r > \tfrac12$ and $p_z$ small, so welfare then strictly decreases in $p_z$.
The last claim is part 4 of the same page. $\square$

The source states these as its Corollaries 6–8. The proofs are this page's own.

## Depends on

- [Social value of information when the complete-information equilibrium is inefficient](social-value-of-information-when-complete-information-equilibrium-is-inefficient.md)
- [Social value of information when the equilibrium is efficient on average](social-value-of-information-when-equilibrium-is-efficient-on-average.md)
- [Efficiency of equilibrium under dispersed information](efficiency-iff-efficient-target-and-coordination.md)

## Proof depends on

None.

## Sources

- G.-M. Angeletos and A. Pavan, "Efficient use of information and social value of information", *Econometrica* 75(4):1103–1142, 2007, <https://doi.org/10.1111/j.1468-0262.2007.00783.x>, Sections 6.1–6.3, equations (17)–(20), Corollaries 6–8 and footnotes 14–16 (printed pp.1123–1126).
