# Exit-barrier parameter increases with the drift

Let $\rho \in \mathbb R$, $\gamma > 0$, $\beta \in (0, 1)$, $\theta_I \in \mathbb R$, $\eta \ge 0$ and $\sigma_Z > 0$, and put $c = (1 - \beta)/\beta$ and $\sigma = \sigma_Z/c$, the volatility of log size in the source's
equation (10). For a drift $\mu \in \mathbb R$ of log size, as in the source's Section V, let

$$\kappa(\mu) = \theta_I + c(\eta - \mu),\qquad R(\mu) = \rho + (\gamma - 1)\kappa(\mu),$$

the growth rate of consumption and $r - \kappa$, where $r = \rho + \gamma\kappa$ is the interest rate. Where $R(\mu) > 0$, let

$$\xi(\mu) = \frac{\mu}{\sigma^2} + \sqrt{\Bigl(\frac{\mu}{\sigma^2}\Bigr)^2 + \frac{R(\mu)}{\sigma^2/2}},$$

the parameter of the source's equation (12) that determines the exit barrier.

**Lemma A2.** On any interval of drifts on which $R > 0$, $\xi$ is strictly increasing in $\mu$ if $\gamma \le 1$, and also if $\gamma > 1$ and

$$\rho > (1 - \gamma)\Bigl[\theta_I + \frac{1 - \beta}{\beta}\eta\Bigr] + \tfrac12(1 - \gamma)^2\sigma_Z^2 .$$

*Proof.* Write $m = \mu/\sigma^2$, $S = \sqrt{m^2 + 2R/\sigma^2}$ and $k = (\gamma - 1)c$, so that $R(\mu) = R_0 - k\mu$ with $R_0 = \rho + (\gamma - 1)(\theta_I + c\eta)$, and $S > |m|$ since $R > 0$.

- *Derivative.* Since $dR/d\mu = -k$,

    $$\frac{d\xi}{d\mu} = \frac{1}{\sigma^2}\Bigl(1 + \frac{m - k}{S}\Bigr) = \frac{S + m - k}{\sigma^2S} .$$

- *Case $\gamma \le 1$.* Then $k \le 0$ and $S + m > 0$, so the derivative is positive.
- *Case $\gamma > 1$.* Then $k > 0$, and the derivative is positive if and only if $S > k - m$. This holds if $k - m \le 0$; otherwise, squaring, it is
    equivalent to $2R/\sigma^2 > k^2 - 2km$, that is, $2R_0 - 2k\mu > \sigma^2k^2 - 2k\mu$, that is, $R_0 > \tfrac12\sigma^2k^2$. Since $\sigma^2k^2 = (\gamma - 1)^2\sigma_Z^2$, this is the displayed
    condition, which does not depend on $\mu$. $\square$

The source states Lemma A2 in its Appendix I, within the existence part of the proof of its Proposition 2, under $r > \kappa$, without a separate
proof; the proof here is this page's own. The source's use of the lemma in the existence argument and Proposition 2 itself are not stated here.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. G. J. Luttmer, "Selection, growth, and the size distribution of firms", *Quarterly Journal of Economics* 122(3):1103–1144, 2007, <https://doi.org/10.1162/qjec.122.3.1103>, equations (6), (10) and (12) (printed pp.1112–1115), and Appendix I, the expression for $r - \kappa$, Lemma A2 and condition (31) (printed p.1140).
