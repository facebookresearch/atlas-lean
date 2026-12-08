# Closing the proof of Théorème 2

Let $M > 0$, $\gamma(s) = M^s \Gamma(s)^2$ and $\Psi(s) = \sum_{n \ge 1} \psi_n n^{-s}$; suppose that $\Psi$ converges absolutely for $\operatorname{Re} s > 1$, that $|\psi_n n^{-1/2}| \le z_n$ for every $n \ge 1$, $z_n$ being the coefficients of $\zeta(2s)^2$, and that $\Psi$ extends holomorphically to an open set $W \supseteq \{\operatorname{Re} s \ge 1\}$ on which $\Psi(s) = (s - 1)\Psi_1(s)$ with $\Psi_1$ holomorphic and $\Psi_1(1) \ne 0$, with $\gamma\Psi$ of rapid decay in the vertical strips of $\{\operatorname{Re} s \ge 1\}$ and $[1 - \eta, \sigma] \times [-\eta', \eta'] \subseteq W$ for some $\sigma > 3/2$, $0 < \eta \le 1/4$ and $\eta' > 0$. Let $c_1 = M\Psi_1(1)$ and $c_5 = \frac{2\pi^4}{3} M^{3/2}$ be the constants of [the evaluation of $J(U)$](../residue-evaluation-of-j-proof/residue-evaluation-of-j.md) and [Oesterlé's bound for $J(U^*)$](../bound-for-j-u-star.md). Then there are a real number $\lambda_0$ and, for $\lambda \ge \lambda_0$, numbers $c_7(\lambda)$, tending to $0$ as $\lambda \to +\infty$, and $\kappa(\lambda) \ge 1$, depending only on $\lambda$, $\Psi$ and $M$, with the following property. Put $c_8(\lambda) = \frac{c_5}{|c_1|}(1 + c_7(\lambda))\kappa(\lambda)$. Let $\lambda \ge \lambda_0$, let $-d$ be a fundamental discriminant with $d > 4$, $h = h(-d)$ and $P(d)$ the set of primes dividing $d$ other than the largest one, and let $G(s) = \sum_{n \ge 1} g_n n^{-s}$ and $F$ satisfy:

- $G$ converges absolutely for $\operatorname{Re} s > 3/2$ and equals there $\prod_p G_p(s)$, $G_p$ being the [Euler factor](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/euler-factor.md) with parameters $\alpha_p, \beta_p, \alpha'_p, \beta'_p$ of absolute value at most $\sqrt p$;
- $|g_n n^{-1/2}| \le \sum_{kl = n} b_k b_l$ for every $n \ge 1$, with $b_n$ the coefficients of the series $B(s)$ of the reduced forms of discriminant $-d$ of [Oesterlé's bound for $J(U^*)$](../bound-for-j-u-star.md);
- $F$ is entire, $F(s) = d^s \gamma(s) \Psi(s) G(s)$ for $\operatorname{Re} s > 3/2$, $F$ is [of rapid decay](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/rapid-decay-in-strips.md) in every vertical strip, $F(2 - s) = F(s)$, and $F(s) = (s - 1)^3 F_1(s)$ with $F_1$ entire.

Then

$$\sup\bigl(\lambda, c_8(\lambda)\bigr) h \ge \min\Bigl(1, \prod_{p \in P(d)} \frac{|G_p(1)|}{1 + p^{-1}}\Bigr) \log d .$$

Conditions (C1)–(C4) give these hypotheses: (C2) and (C3) as they stand, and the rest through [the conditions of Théorème 2](conditions-give-proof-hypotheses.md).

The argument, with $\lambda_0$ and $c_7(\lambda)$ those of [the ratio of the closing constants](../closing-inequalities-proof/ratio-of-the-closing-constants.md). If $d < e^{\lambda h}$, the right side is at most $\log d < \lambda h$. If $d \ge e^{\lambda h}$, then
$J(U) = -J(U^*)$ ([Oesterlé's fundamental identity](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-fundamental-identity.md)), and (3.5.5) and (3.5.6)
([the closing inequalities](../closing-inequalities-proof/closing-inequalities.md)), with $\alpha_6 > 0$ and $\alpha_5/\alpha_6 \le 1 + c_7(\lambda)$, give

$$\log d \prod_{p \in P_U(d)} |G_p(1)| \le \frac{c_5}{|c_1|} (1 + c_7(\lambda))\, h \prod_{p \in P(d)} \Bigl(1 + \frac1p\Bigr);$$

[the comparison of the products over $P_U(d)$ and $P(d)$](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/prod-norm-euler-factor-div-le.md), applied with $P = P(d)$ and $u = U^{-1/2}$, turns the left side into
$\prod_{p \in P(d)} \frac{|G_p(1)|}{1 + p^{-1}} \log d$ up to the factor $\bigl(\frac{1 + U^{-1/2}}{1 - U^{-1/2}}\bigr)^{2 |P(d)|} \le \bigl(\frac{1 + U^{-1/2}}{1 - U^{-1/2}}\bigr)^{2 \log_2 h}$, as $P(d)$ has at most $\log_2 h$ elements
([genus theory](../../genus-two-power-dvd-class-number.md)); this factor is at most a number
$\kappa(\lambda) \ge 1$ depending only on $\lambda$: $U = (\sqrt d/2)^{1/m}$ ([Oesterlé's parameter](../split-primes-below-parameter.md)) with
$m \le 1 + \sqrt{h/2}$, so $\log U \ge (\lambda h/2 - \log 2)/(1 + \sqrt{h/2})$, and $U^{-1/2} \log_2 h$ is bounded for $h \ge 1$ once
$\lambda \ge \lambda_0$ (where $V \ge e^2$; as $m \le h$, $U \ge (\sqrt d/2)^{1/h} = V^{1/2} \ge e$, so $U^{-1/2} < 1$). This gives the statement with $c_8(\lambda) = \frac{c_5}{|c_1|} (1 + c_7(\lambda)) \kappa(\lambda)$.
Oesterlé's constant at the end of §3.5 is $\frac{c_5}{|c_1|} (1 + c_7(\lambda))$, with the factor $\kappa(\lambda)$, which tends to $1$ as $\lambda \to +\infty$, absorbed into $c_7(\lambda)$.

## Depends on

- [Evaluation of $J(U)$ by the residue theorem](../residue-evaluation-of-j-proof/residue-evaluation-of-j.md), for $c_1$
- [Oesterlé's bound for $J(U^*)$](../bound-for-j-u-star.md), for $c_5$
- [Euler Factor](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/euler-factor.md), for $G_p$
- [Rapid Decay In Strips](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/rapid-decay-in-strips.md), for the rapid decay of $\gamma\Psi$ and $F$

## Proof depends on

- [The ratio of the closing constants](../closing-inequalities-proof/ratio-of-the-closing-constants.md), for $\lambda_0$ and $c_7(\lambda)$
- [Oesterlé's fundamental identity](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-fundamental-identity.md), for $J(U) = -J(U^*)$
- [The closing inequalities of Oesterlé's proof](../closing-inequalities-proof/closing-inequalities.md), for (3.5.5) and (3.5.6)
- [Comparing Oesterlé's products over `P_U(d)` and `P(d)`](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/prod-norm-euler-factor-div-le.md), applied with $P = P(d)$ and $u = U^{-1/2}$
- [Genus theory bound on the prime divisors of a fundamental discriminant](../../genus-two-power-dvd-class-number.md), for $|P(d)| \le \log_2 h$
- [Split primes below Oesterlé's parameter $U$](../split-primes-below-parameter.md), for $U$ and $m$
- [The conditions of Théorème 2 give the hypotheses of its proof](conditions-give-proof-hypotheses.md), for the hypotheses on $M$ and $\Psi$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, end of §3.5 (p. 319), the case distinction $d \ge e^{\lambda h}$ and the constant of Théorème 2, [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
