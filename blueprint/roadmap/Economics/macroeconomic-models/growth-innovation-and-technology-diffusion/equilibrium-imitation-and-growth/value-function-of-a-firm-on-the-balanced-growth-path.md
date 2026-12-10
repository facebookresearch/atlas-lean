# Value function of a firm on the balanced growth path

In the [imitation economy with production taxes and search subsidies](growth-factor-with-production-taxes-and-search-subsidies.md), work under the
assumptions of that page: Pareto $f_t$, $m_t = m_0g^t$, a constant interest rate $r > 0$ with $g < 1 + r$, firms with $z \le m_{t+1}$ search, and the
value of a searching firm is $V_t(z) = m_tW + \varsigma z$ on $[m_t, m_{t+1}]$, with $W$ as given there. For $z > m_t$ let

$$\psi_t(z) = \min\{s \in \mathbb{N} : z \le m_{t+1+s}\}$$

be the number of periods the firm produces before it searches. Write $R = 1 + r$.

1. For every $t$, $s \ge 0$ and $z \in (m_{t+s}, m_{t+s+1}]$ (so $\psi_t(z) = s$),

    $$V_t(z) = (1 - \tau)\,\frac{R}{r}\bigl(1 - R^{-s}\bigr)z + R^{-s}\bigl(\varsigma z + m_0g^{t+s}W\bigr) = (1 - \tau)\frac{R}{r}z + R^{-s}\Bigl(\varsigma z + m_0g^{t+s}W - (1 - \tau)\frac{R}{r}z\Bigr).$$

    The first term of the second form is the value of producing forever and the second is the option value of search.

2. $V_t(z)/z \to (1 - \tau)R/r$ as $z \to \infty$, for every $t$.

*Proof.* Part 1, by induction on $s$. For $s = 0$ the firm searches at $t$ and the formula is the assumed search value. For $s \ge 1$ the firm
produces at $t$, so by the firm's Bellman equation $V_t(z) = (1 - \tau)z + V_{t+1}(z)/R$. Since $z \in (m_{(t+1)+(s-1)}, m_{(t+1)+(s-1)+1}]$, the
induction hypothesis at $t + 1$ and $s - 1$ gives

$$V_t(z) = (1 - \tau)z\Bigl[1 + \frac{1 - R^{1-s}}{r}\Bigr] + R^{-s}\bigl(\varsigma z + m_0g^{t+s}W\bigr),$$

and $1 + (1 - R^{1-s})/r = (R - R^{1-s})/r = (R/r)(1 - R^{-s})$. The second form is the same expression regrouped.

Part 2: $\psi_t(z) \to \infty$ as $z \to \infty$. For $z \in (m_{t+s}, m_{t+s+1}]$, $0 < m_0g^{t+s} = m_{t+s} < z$, so

$$\Bigl|\frac{V_t(z)}{z} - (1 - \tau)\frac{R}{r}\Bigr| \le R^{-s}\Bigl((1 - \tau)\frac{R}{r} + \varsigma + |W|\Bigr) \to 0 . \qquad\square$$

The source (Appendix E) gives the general form (E3) with time-varying interest rates, its constant-rate form (E4)–(E5), and the balanced-growth
form (E7). It states the limit as the approximation $V_t(z) \approx (1 - \tau)\frac{1 + r}{r}z$ for $z \gg m_t$ (E6), under "$1 + r > g$". On the balanced
growth path part 2 needs only that $W$ is finite, which $g < 1 + r$ ensures. The search branch of (E7) is the case $s = 0$ of part 1. The source's further remark that the
option value of search is decreasing in $z$ is not stated here. The proofs are this page's own.

## Depends on

- [Growth factor with production taxes and search subsidies](growth-factor-with-production-taxes-and-search-subsidies.md)

## Proof depends on

None.

## Sources

- J. Perla and C. Tonetti, "Equilibrium imitation and growth", *Journal of Political Economy* 122(1):52–76, 2014, <https://doi.org/10.1086/674362>, online Appendix E, equations (E1)–(E7) (copy pp.30–31).
