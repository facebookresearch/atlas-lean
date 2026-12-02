# Scale and composition decomposition of the welfare index

In the [Fajgelbaum–Grossman–Helpman model](nested-logit-quality-model.md) with two quality levels $0 < L < H$, write $\phi_q(y) = e^{(y - c_q)q - \theta_q}$, and for positive numbers $m_L, m_H$ (numbers of varieties, or effective numbers in a trading country) let

$$v(y) = m_H^{\theta_H}\phi_H(y) + m_L^{\theta_L}\phi_L(y), \qquad \rho_q(y) = \frac{m_q^{\theta_q}\phi_q(y)}{v(y)},$$

the index with which, in the source, the average welfare of consumers with income $y$ increases, and the fraction of them who buy quality $q$. Let $s \mapsto m_q(s) > 0$ ($q = L, H$) be differentiable on an open interval, and let $r_L(s), r_H(s) > 0$ be weights with $r_L + r_H = 1$. Write $\dot z = d\ln z/ds$.

**Theorem.** For every income $y$:

1. $\dot v(y) = \theta_H\rho_H(y)\,\dot m_H + \theta_L\rho_L(y)\,\dot m_L$.
2. Put $S = r_H\dot m_H + r_L\dot m_L$. Then

    $$\dot v(y) = \bigl[\theta_L\rho_L(y) + \theta_H\rho_H(y)\bigr]\,S + r_Hr_L\Bigl[\theta_H\frac{\rho_H(y)}{r_H} - \theta_L\frac{\rho_L(y)}{r_L}\Bigr](\dot m_H - \dot m_L).$$

3. *(Autarky, (13).)* If $m_q = n_q$ are the numbers of varieties of an economy with population $N(s) > 0$ (differentiable) and break-even sales $x_q$ satisfying the aggregate demand condition $n_Lx_L + n_Hx_H = N$, and $r_q = n_qx_q/N$, then $S = \dot N$.
4. *(Trade, (17).)* If $m_q = \tilde n^k_q$ are the effective numbers of country $k$, with fixed population $N^k$ and differentiable $\lambda_q(s) \in (0, 1)$, satisfying $\tilde n^k_Lx_L/(1 + \lambda_L) + \tilde n^k_Hx_H/(1 + \lambda_H)$ ${}= N^k$, and $r_q = \tilde n^k_qx_q/\bigl((1 + \lambda_q)N^k\bigr)$, then $S = r_H\,\dot{(1 + \lambda_H)} + r_L\,\dot{(1 + \lambda_L)}$.

**Proof.** (1) $\ln v = \ln\sum_q e^{\theta_q\ln m_q}\phi_q$, so $d\ln v/ds = \sum_q\theta_q\dot m_q\,m_q^{\theta_q}\phi_q/v$.

(2) Since $r_H + r_L = 1$, $\dot m_H = S + r_L(\dot m_H - \dot m_L)$ and $\dot m_L = S - r_H(\dot m_H - \dot m_L)$. Substituting in (1) gives the coefficient $\theta_H\rho_H + \theta_L\rho_L$ for $S$ and

$$\theta_H\rho_Hr_L - \theta_L\rho_Lr_H = r_Hr_L(\theta_H\rho_H/r_H - \theta_L\rho_L/r_L)$$

for $\dot m_H - \dot m_L$.

(3) Differentiating $n_Lx_L + n_Hx_H = N$ and dividing by $N$ gives $r_L\dot n_L + r_H\dot n_H = \dot N$; the $r_q$ are positive and sum to $1$.

(4) Differentiating the constraint and dividing by $N^k$ gives $\sum_qr_q(\dot{\tilde n}{}^k_q - \dot{(1 + \lambda_q)}) = 0$; the $r_q$ are positive and sum to $1$.

## Depends on

- [Fajgelbaum–Grossman–Helpman model of income distribution and product quality](nested-logit-quality-model.md)

## Proof depends on

No page: the proof differentiates and substitutes, as shown above.

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: the welfare index (12), the formula for $\hat v(y)$, the aggregate-demand identity $r_H\hat n_H + r_L\hat n_L = \hat N$ and the decomposition (13), p. 734; the index $v^k(y)$ and the decomposition (17), p. 741; the aggregate condition for country $k$ is the sum of the two equations (15) (p. 738), as in Appendix C (A4)–(A5), p. 760. The composition terms above agree with the source's. **Disclosed difference:** the published page prints the scale coefficient in (13) and (17) as $\theta_L\rho_L(y)/\rho_L + \theta_H\rho_H(y)/\rho_H$, where $\rho_q$ without an argument is the economy-wide fraction buying $q$ (written $r_q$ here). This page uses $\theta_L\rho_L(y) + \theta_H\rho_H(y)$ because that is what part 1 gives after the substitution in part 2: with $\theta_L = \theta_H = \theta$ and $\dot m_H = \dot m_L = \dot N$, part 1 gives $\dot v = \theta\dot N$. The source's qualitative reading (a positive scale effect at every income) holds with either coefficient. The source states welfare results for welfare itself through McFadden's result; the page states them for the index. Read in the published version.
