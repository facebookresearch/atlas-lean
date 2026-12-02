# Trade equilibrium with incomplete specialization and two quality levels

In the [Fajgelbaum–Grossman–Helpman model](nested-logit-quality-model.md), let there be two countries $k \in \{R, P\}$ and two quality levels $Q = \{L, H\}$ with $0 < L < H$, with populations $N^k > 0$, income distributions $G^k$ (expectation $\mathbb E^k$), and the same technologies $f_q > 0$, $c_q$ and tastes $\theta_q \in (0, 1)$ in both. Shipping a good of quality $q$ abroad costs $t_q > 0$ in units of the homogeneous good, and firms price at the common mark-ups of the source. Write $\lambda_q = e^{-t_qq/\theta_q} \in (0, 1)$, $\phi_q(y) = e^{(y - c_q)q - \theta_q}$ and $x_q = f_qq/\theta_q$, and for numbers of varieties $n^k_q \ge 0$ produced in country $k$ define the *effective numbers of firms* $\tilde n^k_q = n^k_q + \lambda_qn^l_q$ ($l \ne k$).

As derived in the source from the open-economy demand and the break-even condition, a *trade equilibrium with incomplete specialization* is a family $(n^k_q)$ with every $n^k_q > 0$ whose effective numbers solve

$$\frac{x_q}{1 + \lambda_q} = N^k\,\mathbb E^k\Bigl[\frac{(\tilde n^k_q)^{\theta_q - 1}\phi_q(y)}{(\tilde n^k_L)^{\theta_L}\phi_L(y) + (\tilde n^k_H)^{\theta_H}\phi_H(y)}\Bigr] \qquad (q = L, H,\ k = R, P).$$

**Theorem.**

1. For each country $k$ this pair of equations has exactly one solution $(\tilde n^k_L, \tilde n^k_H)$ with both entries positive.
2. With these solutions, a trade equilibrium with incomplete specialization exists if and only if

    $$\lambda_q < \frac{\tilde n^R_q}{\tilde n^P_q} < \frac{1}{\lambda_q} \qquad (q = L, H),$$

    and it is then unique, with $n^k_q = (\tilde n^k_q - \lambda_q\tilde n^l_q)/(1 - \lambda_q^2)$.

3. In it, $n^R_q > n^P_q$ if and only if $\tilde n^R_q > \tilde n^P_q$.

**Proof.** (1) For fixed $k$ the pair of equations is the market-clearing system of the [unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md) for population $N^k$ and income distribution $G^k$, with $x_q$ replaced by $x_q/(1 + \lambda_q) > 0$, that is with $f_q$ replaced by $f_q/(1 + \lambda_q)$; that theorem gives exactly one solution with both entries positive.

(2) For each $q$, the map

$$(n^R_q, n^P_q) \mapsto (\tilde n^R_q, \tilde n^P_q) = (n^R_q + \lambda_qn^P_q, n^P_q + \lambda_qn^R_q)$$

is linear with determinant $1 - \lambda_q^2 > 0$, so it is a bijection of $\mathbb R^2$, with inverse $n^k_q = (\tilde n^k_q - \lambda_q\tilde n^l_q)/(1 - \lambda_q^2)$. A trade equilibrium is a family with every $n^k_q > 0$ whose effective numbers solve the system; for $n^k_q > 0$ the effective numbers are positive, so by (1) they are the unique positive solutions. Hence an equilibrium exists exactly when the inverse map sends those solutions to positive numbers, that is when $\tilde n^R_q > \lambda_q\tilde n^P_q$ and $\tilde n^P_q > \lambda_q\tilde n^R_q$ for both $q$, which is the stated condition; and it is then unique.

(3)

$$n^R_q - n^P_q = \bigl[(\tilde n^R_q - \tilde n^P_q)(1 + \lambda_q)\bigr]/(1 - \lambda_q^2) = (\tilde n^R_q - \tilde n^P_q)/(1 - \lambda_q),$$

which has the sign of $\tilde n^R_q - \tilde n^P_q$.

## Depends on

- [Fajgelbaum–Grossman–Helpman model of income distribution and product quality](nested-logit-quality-model.md)

## Proof depends on

- [Unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md)

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section IV, pp. 736–739, the open-economy demand (14), the break-even sales, the equilibrium conditions (15) ("the proof of proposition 1 guarantees that (15) has a unique solution with a positive number of effective firms of each type in each country"), the numbers of varieties (16) and the positivity condition after it, and the comparison of $n^R_q$ with $n^P_q$ through $\tilde n^R_q$ and $\tilde n^P_q$. The source states only that the condition always holds for $\lambda_q$ near zero and generically fails near one; the page states the exact condition. The derivation of (15) from the model is the source's and is taken as the definition of the equilibrium here. Formulas read from rendered page images of the published (University of Chicago Press typeset, not JSTOR) copy. (Read in the published version.)
- Proposition 2 of the source (the home-market effect for sufficiently high trade costs) and Proposition 3 are not stated here.
