# Equilibrium correlation of gene frequencies in the one-dimensional stepping-stone model

Let `$m_1,m_\infty\in\mathbb R$` satisfy `$m_1 > 0$` and `$m_\infty > 0$` with `$m_1 + m_\infty \le 1$`, and put `$\alpha = 1 - m_1 - m_\infty$` and
`$\beta = m_1/2$`. Let

$$R_1 = \sqrt{(1 + \alpha)^2 - (2\beta)^2}, \qquad R_2 = \sqrt{(1 - \alpha)^2 - (2\beta)^2},$$

$$\lambda_2 = \frac{1}{2\beta}\bigl\{(1 - \alpha) - R_2\bigr\}, \qquad
\lambda_4 = \frac{-1}{2\beta}\bigl\{(1 + \alpha) - R_1\bigr\},$$

so that `$1 > \lambda_2 > 0$` and `$-1 < \lambda_4 < 0$`. Suppose that a real sequence `$(r_k)_{k \ge 0}$` with
`$r_0 = 1$` and `$r_k \to 0$` as `$k \to \infty$` satisfies the equilibrium equations of the one-dimensional
stepping-stone model of Kimura and Weiss for the correlations `$r_k$` between the gene frequencies of two colonies
`$k$` steps apart:

$$(\alpha^2 + 2\beta^2 - 1)r_k + 2\alpha\beta(r_{k+1} + r_{k-1}) + \beta^2(r_{k+2} + r_{k-2}) = 0
\qquad (k \ge 2),$$

$$(\alpha^2 + 2\beta^2 - 1)r_1 + 2\alpha\beta(r_2 + 1) + \beta^2(r_3 + r_1) = 0.$$

Then for every `$k \ge 0$`

$$r_k = C_2\lambda_2^k + C_4\lambda_4^k, \qquad C_2 = \frac{R_1}{R_1 + R_2}, \quad C_4 = \frac{R_2}{R_1 + R_2}.$$

If moreover `$N_e,\bar p\in\mathbb R$`, `$N_e > 0$`, `$0 \le \bar p \le 1$`, and a real number `$V_p$` satisfies the equilibrium equation for the
variance of the gene frequency among colonies,

$$V_p\Bigl\{1 - \alpha^2 - 4\alpha\beta r_1 - 2\beta^2(1 + r_2) + \frac{1}{2N_e}\Bigr\} = \frac{\bar p(1 - \bar p)}{2N_e},$$

then

$$V_p = \frac{\bar p(1 - \bar p)}{1 + 2N_eC_0}, \qquad C_0 = \frac{2R_1R_2}{R_1 + R_2}.$$

## Expansion

The following are derived here, not stated in the sources.

- The characteristic polynomial of (1.4) factors as
  $\beta^2\lambda^4 + 2\alpha\beta\lambda^3 + (\alpha^2 + 2\beta^2 - 1)\lambda^2 + 2\alpha\beta\lambda + \beta^2
  = \bigl(\beta\lambda^2 - (1 - \alpha)\lambda + \beta\bigr)\bigl(\beta\lambda^2 + (1 + \alpha)\lambda + \beta\bigr)$,
  so $\lambda_1\lambda_2 = 1$ and $\lambda_3\lambda_4 = 1$. Under the hypotheses, $1 - \alpha = m_1 + m_\infty > m_1 = 2\beta$,
  so $R_2 > 0$ and $1 > \lambda_2 > 0$; and $m_1 < 1$, so $1 + \alpha = 2 - m_1 - m_\infty > m_1 = 2\beta$, so
  $R_1 > 0$ and $-1 < \lambda_4 < 0$. The four roots are therefore distinct, and (1.4) for $k \ge 2$ is a linear
  recurrence of order $4$ for $(r_k)_{k \ge 0}$, with leading coefficient $\beta^2 \ne 0$.
- The added hypotheses are needed as follows. $\lambda_2$ and $\lambda_4$ divide by $\beta = m_1/2$, so $m_1 > 0$. The bound
  $m_1 + m_\infty \le 1$, with $m_\infty > 0$, gives $m_1 < 1$, hence $2m_1 + m_\infty < 2$, which is what the first
  item uses for $R_1 > 0$ and $-1 < \lambda_4 < 0$. For $m_\infty = 0$ (and $0 < m_1 < 1$), $R_2 = 0$ and
  $\lambda_2 = 1$, so the clause $1 > \lambda_2$ fails and $C_2\lambda_2^k + C_4\lambda_4^k = 1$ for every $k$; then
  $1$ is a double root of the characteristic polynomial and $|\lambda_3| > 1$, so the only solution of (1.4) with
  $r_0 = 1$ and $r_k \to 0$ is $\lambda_4^k$. Extended to all integers $k$, $\lambda_4^k$ satisfies (1.4) at $k = 1$,
  so the left side of (1.5) at $r_k = \lambda_4^k$ is $\beta^2(\lambda_4 - \lambda_4^{-1}) = \beta^2(\lambda_4 - \lambda_3)
  = \beta R_1 = m_1\sqrt{1 - m_1} > 0$, and no sequence then satisfies the hypotheses.
- Numerically, for $(m_1, m_\infty)$ = (0.1, 0.00004), (0.1, 0.01), (0.5, 0.3), (0.9, 0.1), (0.01, 0.002),
  (0.6, 0.4) and (0.999, 0.001), the sequence $C_2\lambda_2^k + C_4\lambda_4^k$ satisfies (1.5) and (1.4) for
  $2 \le k < 40$ to within $10^{-15}$, and $1 - \alpha^2 - 4\alpha\beta r_1 - 2\beta^2(1 + r_2)$ agrees with $C_0$ to
  within $10^{-15}$, which is the step from (1.3) to (1.10).

Proof prerequisites:

- [Closed form for linear recurrences with distinct characteristic roots](../../../../Algebra/algebraic-identities/binet-formulas-for-linear-recurrences/exists-unique-eq-sum-pow-of-injective.md)

## Sources

- M. Kimura and G. H. Weiss, "The stepping stone model of population structure and the decrease of genetic
  correlation with distance", *Genetics* 49 (1964), 561–576, <https://doi.org/10.1093/genetics/49.4.561>:
  p. 562, the model (1.1) and the replacement of $m_\infty$ under mutation; p. 563, the equilibrium equations
  (1.3)–(1.5); p. 564, the roots (1.6) with $\lambda_1 > 1$, $1 > \lambda_2 > 0$, $\lambda_3 < -1$,
  $-1 < \lambda_4 < 0$, the solution (1.7)–(1.9) and the variance (1.10) with $C_0 = 2R_1R_2/(R_1 + R_2)$; p. 565,
  the approximations (1.12) and (1.13); p. 571, the independence of the correlation from the number of
  individuals; p. 575, the summary.
