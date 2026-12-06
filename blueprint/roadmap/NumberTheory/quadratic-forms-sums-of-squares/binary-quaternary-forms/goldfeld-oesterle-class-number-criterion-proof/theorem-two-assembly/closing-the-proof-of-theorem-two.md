# Closing the proof of Théorème 2

Let $M > 0$, $\gamma(s) = M^s \Gamma(s)^2$ and $\Psi$ be as in [the conditions of Théorème 2](conditions-give-proof-hypotheses.md), let $c_1$ and $c_5$ be the constants of
[the evaluation of $J(U)$](../residue-evaluation-of-j-proof/residue-evaluation-of-j.md) and [Oesterlé's bound for $J(U^*)$](../bound-for-j-u-star.md), and let $\lambda_0$ and $c_7(\lambda)$ be as in
[the ratio of the closing constants](../closing-inequalities-proof/ratio-of-the-closing-constants.md). Then for every $\lambda \ge \lambda_0$ there is a constant $c_8(\lambda)$, depending only on
$\lambda$, $\Psi$ and $M$, such that for every fundamental discriminant $-d$ with $d > 4$ and every $G$ satisfying the conditions (C1)–(C4) of [that page](conditions-give-proof-hypotheses.md) for
$K = \mathbb{Q}(\sqrt{-d})$, with $h = h(-d)$,

$$\sup\bigl(\lambda, c_8(\lambda)\bigr) h \ge \min\Bigl(1, \prod_{p \in P(d)} \frac{|G_p(1)|}{1 + p^{-1}}\Bigr) \log d .$$

The argument. If $d < e^{\lambda h}$, the right side is at most $\log d < \lambda h$. If $d \ge e^{\lambda h}$, then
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

- [The conditions of Théorème 2 give the hypotheses of its proof](conditions-give-proof-hypotheses.md), for (C1)–(C4)
- [Evaluation of $J(U)$ by the residue theorem](../residue-evaluation-of-j-proof/residue-evaluation-of-j.md), for $c_1$
- [Oesterlé's bound for $J(U^*)$](../bound-for-j-u-star.md), for $c_5$
- [The ratio of the closing constants](../closing-inequalities-proof/ratio-of-the-closing-constants.md), for $\lambda_0$ and $c_7(\lambda)$

## Proof depends on

- [Oesterlé's fundamental identity](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-fundamental-identity.md), for $J(U) = -J(U^*)$
- [The closing inequalities of Oesterlé's proof](../closing-inequalities-proof/closing-inequalities.md), for (3.5.5) and (3.5.6)
- [Comparing Oesterlé's products over `P_U(d)` and `P(d)`](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/prod-norm-euler-factor-div-le.md), applied with $P = P(d)$ and $u = U^{-1/2}$
- [Genus theory bound on the prime divisors of a fundamental discriminant](../../genus-two-power-dvd-class-number.md), for $|P(d)| \le \log_2 h$
- [Split primes below Oesterlé's parameter $U$](../split-primes-below-parameter.md), for $U$ and $m$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, end of §3.5 (p. 319), the case distinction $d \ge e^{\lambda h}$ and the constant of Théorème 2, [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
