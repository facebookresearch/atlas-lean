# Local stability of the interior equilibrium E05

This page asks for which ratios of perceived risks the partial-engagement equilibrium of the household breeding-site control game is locally asymptotically stable. It answers the question with the Routh–Hurwitz criterion.

**Model.** Aquatic mosquitoes $L_v$, adult mosquitoes $A_v$ and the fraction $w \in [0,1]$ of households removing breeding sites evolve by

$$\begin{aligned}
\dot L_v &= rbA_v\Big(1 - \frac{L_v}{K_v(w)}\Big) - (\nu_L + \mu_L)L_v, \qquad K_v(w) = K_{v_{\max}} - w\,(K_{v_{\max}} - K_{v_{\min}}),\\
\dot A_v &= \nu_L L_v - \mu_A A_v,\\
\dot w &= k\,w(1-w)\big(-r_c + r_d\,m\,A_v\big),
\end{aligned}$$

where control lowers the aquatic carrying capacity from $K_{v_{\max}}$ to $K_{v_{\min}}$, $r_c > 0$ is the perceived cost of control and $r_d m A_v$ the perceived risk of not controlling, which grows with mosquito abundance (imitation dynamics with rate $k$). Here $r$ is the proportion of females among mosquitoes, $b$ the number of eggs a female lays per unit of time, $\nu_L$ the rate at which aquatic mosquitoes become adults, $\mu_L$ and $\mu_A$ the death rates of aquatic and adult mosquitoes, $r_d > 0$ the perceived risk of mosquito-borne infection and $m$ the sensitivity of household behavior to mosquito abundance. Points are written $(L_v, A_v, w)$. Let

$$N = \frac{\nu_L\, r b}{(\nu_L + \mu_L)\mu_A}, \qquad \alpha = \frac{m\nu_L}{\mu_A},$$

so $N$ is the basic offspring number, the average number of adult mosquitoes one adult produces in its lifetime. Assume $N > 1$ and $\alpha K_{v_{\min}}(1 - 1/N) \le r_c/r_d \le \alpha K_{v_{\max}}(1 - 1/N)$, so that the partial-engagement equilibrium

$$E_{05} = \left(\frac{\mu_A r_c}{r_d m \nu_L},\ \frac{r_c}{r_d m},\ \frac{K_{v_{\max}} - \frac{\mu_A r_c}{r_d m\nu_L(1 - 1/N)}}{K_{v_{\max}} - K_{v_{\min}}}\right)$$

exists. Let $\lambda^3 + a_2\lambda^2 + a_1\lambda + a_0$ be the characteristic polynomial of the Jacobian matrix of the model at $E_{05}$, and let

$$B = \alpha\Big(1 - \frac1N\Big)\big(K_{v_{\max}} + K_{v_{\min}}\big),\qquad C = \alpha^2\Big(1 - \frac1N\Big)^2K_{v_{\max}}K_{v_{\min}} + Q\,\alpha\big(K_{v_{\max}} - K_{v_{\min}}\big)\Big(1 - \frac1N\Big),\qquad Q = \frac{\mu_A^2 + rb\nu_L}{k\mu_Ar_d}.$$

When $B^2 \ge 4C$, let $x_1 = \frac{B - \sqrt{B^2 - 4C}}{2}$ and $x_2 = \frac{B + \sqrt{B^2 - 4C}}{2}$, so $x_1 \le x_2$ are the two real roots of $f(x) = x^2 - Bx + C$.

**Theorem.** The Routh–Hurwitz quantity $a_2a_1 - a_0$ at $E_{05}$ has the sign of the quadratic $f(x) = x^2 - Bx + C$ in $x = r_c/r_d$. If $B^2 < 4C$, $E_{05}$ is locally asymptotically stable for $\alpha K_{v_{\min}}(1 - 1/N) < r_c/r_d < \alpha K_{v_{\max}}(1 - 1/N)$; if $B^2 \ge 4C$, it is locally asymptotically stable for $r_c/r_d \in \bigl(\alpha K_{v_{\min}}(1 - 1/N), x_1\bigr) \cup \bigl(x_2, \alpha K_{v_{\max}}(1 - 1/N)\bigr)$, where $x_1 \le x_2$ are the roots of $f$.

## Depends on

- [Existence of the interior equilibrium E05](existence-of-the-interior-equilibrium-e05.md)

## Proof depends on

- [Routh–Hurwitz criterion for cubic polynomials](../../../../Analysis/control-theory/feedback-stability-and-classical-design/routh-hurwitz-criterion-for-cubic-polynomials.md)

## Expansion

Linearizing at $E_{05}$ gives a cubic characteristic polynomial $\lambda^3 + a_2\lambda^2 + a_1\lambda + a_0$ with $a_0, a_2 > 0$, so stability is decided by the sign of $a_2a_1 - a_0$.

## Sources

- M. R. Rahman, C. Kottegoda and L. M. Stolerman, "Oscillatory Regimes in a Game-Theoretic Model for Mosquito Population Dynamics under Breeding Site Control", *Mathematical Biosciences* 402 (2026), 109831, Theorem 3, <https://doi.org/10.1016/j.mbs.2026.109831> (preprint arXiv:2601.05222).
