# Social value of information when the equilibrium is efficient on average

In a [quadratic economy with dispersed information](quadratic-economy-with-dispersed-information.md), suppose the complete-information
equilibrium is efficient, $\kappa = \kappa^*$, and let $\alpha$ and $\alpha^*$ be the equilibrium and optimal degrees of coordination, both less than one. Measure
information by its *accuracy* $\sigma^{-2} = \sigma_x^{-2} + \sigma_z^{-2}$, the precision of an agent's posterior about $\theta$, and its *commonality*
$\delta = \sigma_z^{-2}/\sigma^{-2} \in (0, 1)$. Let welfare be ex ante utility $\mathbb{E}u$ in the linear equilibrium. Then:

1. $\mathbb{E}u = \mathbb{E}W(\kappa^*, 0, \theta) - L$, where

    $$L = \frac{\kappa_1^2\sigma^2}{2(1 - \alpha + \alpha\delta)^2}\Bigl[|W_{KK}|\,\delta + |W_{\sigma\sigma}|(1 - \alpha)^2(1 - \delta)\Bigr],$$

    and welfare strictly increases with accuracy $\sigma^{-2}$ for given $\delta$.

2. *Efficient economies* ($\alpha = \alpha^*$): welfare strictly increases with $\delta$ if $\alpha > 0$, strictly decreases if $\alpha < 0$, and does not depend on
    $\delta$ if $\alpha = 0$.

3. *Inefficient coordination* ($\alpha \ne \alpha^*$): welfare strictly increases with $\delta$ if $\alpha^* \ge \alpha > 0$, and strictly decreases if $\alpha^* \le \alpha < 0$.

4. For given precision of the other signal: welfare can decrease with the precision of public information $\sigma_z^{-2}$ only if it decreases with $\delta$, and with
    the precision of private information $\sigma_x^{-2}$ only if it increases with $\delta$. Welfare increases with $\sigma_z^{-2}$ if $\alpha^* \ge \alpha \ge 0$, and with
    $\sigma_x^{-2}$ if $\alpha^* \le \alpha \le 0$.

*Proof.* Part 1. By [efficient allocation under dispersed information](efficient-use-of-dispersed-information.md),

$$\mathbb{E}u = \mathbb{E}W(\kappa^*, 0, \theta) + \frac{W_{KK}}{2}\mathbb{E}(K - \kappa^*)^2 + \frac{W_{\sigma\sigma}}{2}\mathbb{E}(k - K)^2.$$

By
[complementarity, dispersion and non-fundamental volatility](complementarity-dispersion-and-nonfundamental-volatility.md),
$K - \kappa = \kappa_1\gamma(z - \theta)$ and $k - K = \kappa_1(1 - \gamma)(x - \theta)$, both of mean zero, with $\gamma = \delta/(1 - \alpha(1 - \delta))$. With
$\sigma_x^2 = \sigma^2/(1 - \delta)$ and $\sigma_z^2 = \sigma^2/\delta$,

$$\mathbb{E}(K - \kappa)^2 = \frac{\kappa_1^2\sigma^2\delta}{(1 - \alpha + \alpha\delta)^2},\qquad \mathbb{E}(k - K)^2 = \frac{\kappa_1^2\sigma^2(1 - \alpha)^2(1 - \delta)}{(1 - \alpha + \alpha\delta)^2},$$

which gives $L$. The bracket is positive and $\kappa_1 \ne 0$, so $L$ is proportional to $\sigma^2$, and $\mathbb{E}W(\kappa^*, 0, \theta)$ does not depend on information.

For parts 2–3, write $a = |W_{KK}|$ and $b = |W_{\sigma\sigma}|$. Then $\alpha^* = 1 - W_{KK}/W_{\sigma\sigma}$ gives $a = b(1 - \alpha^*)$. Write $c = 1 - \alpha + \alpha\delta > 0$ and

$$f(\delta) = \frac{(1 - \alpha^*)\delta + (1 - \alpha)^2(1 - \delta)}{c^2},$$

so $L \propto f$. Differentiating, $f'(\delta)$ has the sign of

$$s = (1 - \alpha^*)(1 - \alpha - \alpha\delta) - (1 - \alpha)^2(1 + \alpha - \alpha\delta) .$$

*Part 2.* With $\alpha^* = \alpha$, $f = (1 - \alpha)/c$, so $f' = -\alpha(1 - \alpha)/c^2$, which has the sign of $-\alpha$.

*Part 3.* At $\alpha^* = \alpha$, $s = -(1 - \alpha)\alpha c$, which is negative for $\alpha > 0$ and positive for $\alpha < 0$.

- Let $\alpha^* \ge \alpha > 0$. If $1 - \alpha - \alpha\delta \ge 0$, then $s \le -(1 - \alpha)\alpha c < 0$, because $1 - \alpha^* \le 1 - \alpha$. If $1 - \alpha - \alpha\delta < 0$, the first term of
    $s$ is negative, because $\alpha^* < 1$, and the second is negative, because $1 + \alpha(1 - \delta) > 0$. Either way $f' < 0$ and welfare increases.

- Let $\alpha^* \le \alpha < 0$. Then $1 - \alpha - \alpha\delta > 0$ and $1 - \alpha^* \ge 1 - \alpha$, so $s \ge -(1 - \alpha)\alpha c > 0$. Welfare decreases.

*Part 4.* With the other precision fixed,

$$\partial\sigma^{-2}/\partial\sigma_z^{-2} = \partial\sigma^{-2}/\partial\sigma_x^{-2} = 1,$$

while
$\partial\delta/\partial\sigma_z^{-2} = \sigma_x^{-2}\sigma^4 > 0$ and $\partial\delta/\partial\sigma_x^{-2} = -\sigma_z^{-2}\sigma^4 < 0$. By part 1 the accuracy effect is always positive,
so a negative total effect requires the stated sign of the commonality effect. The sufficient conditions follow from parts 2–3. At $\alpha = 0$,
$f' = -\alpha^*$, which is $\le 0$ when $\alpha^* \ge 0$ and $\ge 0$ when $\alpha^* \le 0$. $\square$

The source states these as its Propositions 5 and 7 and Corollary 4. The proofs are this page's own.

## Depends on

- [Efficient allocation under dispersed information](efficient-use-of-dispersed-information.md)
- [Complementarity, dispersion and non-fundamental volatility](complementarity-dispersion-and-nonfundamental-volatility.md)

## Proof depends on

None.

## Sources

- G.-M. Angeletos and A. Pavan, "Efficient use of information and social value of information", *Econometrica* 75(4):1103–1142, 2007, <https://doi.org/10.1111/j.1468-0262.2007.00783.x>:
    - Section 5.1 (accuracy and commonality, printed p.1117);
    - Sections 5.3–5.4, Propositions 5 and 7, Corollary 4 and footnote 11 (printed pp.1118–1120);
    - the Appendix proofs (printed pp.1135–1137).
