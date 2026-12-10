# Hopf bifurcation at the interior equilibrium E05

This page asks at which ratios of perceived risks the partial-engagement equilibrium of the household breeding-site control game undergoes a Hopf bifurcation. Such a bifurcation is the onset of joint oscillations of mosquitoes and household behavior.

**Model.** Aquatic mosquitoes $L_v$, adult mosquitoes $A_v$ and the fraction $w \in [0,1]$ of households removing breeding sites evolve by

$$\begin{aligned}
\dot L_v &= rbA_v\Big(1 - \frac{L_v}{K_v(w)}\Big) - (\nu_L + \mu_L)L_v, \qquad K_v(w) = K_{v_{\max}} - w\,(K_{v_{\max}} - K_{v_{\min}}),\\
\dot A_v &= \nu_L L_v - \mu_A A_v,\\
\dot w &= k\,w(1-w)\big(-r_c + r_d\,m\,A_v\big),
\end{aligned}$$

where control lowers the aquatic carrying capacity from $K_{v_{\max}}$ to $K_{v_{\min}}$, $r_c > 0$ is the perceived cost of control and $r_d m A_v$ the perceived risk of not controlling, which grows with mosquito abundance (imitation dynamics with rate $k > 0$). Here $r$ is the proportion of females among mosquitoes, $b$ the number of eggs a female lays per unit of time, $\nu_L$ the rate at which aquatic mosquitoes become adults, $\mu_L$ and $\mu_A$ the death rates of aquatic and adult mosquitoes, $r_d > 0$ the perceived risk of mosquito-borne infection and $m$ the sensitivity of household behavior to mosquito abundance. Points are written $(L_v, A_v, w)$. Let

$$N = \frac{\nu_L\, r b}{(\nu_L + \mu_L)\mu_A}, \qquad \alpha = \frac{m\nu_L}{\mu_A},$$

so $N$ is the basic offspring number, the average number of adult mosquitoes one adult produces in its lifetime. Assume $N > 1$ and $\alpha K_{v_{\min}}(1 - 1/N) \le r_c/r_d \le \alpha K_{v_{\max}}(1 - 1/N)$, so that the partial-engagement equilibrium

$$E_{05} = \left(\frac{\mu_A r_c}{r_d m \nu_L},\ \frac{r_c}{r_d m},\ \frac{K_{v_{\max}} - \frac{\mu_A r_c}{r_d m\nu_L(1 - 1/N)}}{K_{v_{\max}} - K_{v_{\min}}}\right)$$

exists, and let

$$B = \alpha\Big(1 - \frac1N\Big)\big(K_{v_{\max}} + K_{v_{\min}}\big),\qquad C = \alpha^2\Big(1 - \frac1N\Big)^2K_{v_{\max}}K_{v_{\min}} + Q\,\alpha\big(K_{v_{\max}} - K_{v_{\min}}\big)\Big(1 - \frac1N\Big),\qquad Q = \frac{\mu_A^2 + rb\nu_L}{k\mu_Ar_d}.$$

The bifurcation parameter is the imitation rate $k$, on which $C$ depends through $Q$. A Hopf bifurcation at $E_{05}$ means that, as $k$ varies, a pair of complex conjugate eigenvalues of the Jacobian matrix of the model at $E_{05}$ crosses the imaginary axis, while the remaining eigenvalue stays negative.

**Theorem.** *(Hopf bifurcation.)* At $E_{05}$, for $B^2 > 4C$ a Hopf bifurcation occurs at
$$\frac{r_c}{r_d} = \alpha\,\frac{K_{v_{\max}} + K_{v_{\min}}}{2}\Big(1 - \frac1N\Big) \pm \frac{\sqrt{B^2 - 4C}}{2}.$$

## Depends on

- [Statement of the local Hopf bifurcation theorem on ℝᴺ](../../../systems-biology/regulatory-and-signalling-circuits/three-variable-repressilator/hopf-bifurcation-theorem.md)
- [Existence of the interior equilibrium E05](existence-of-the-interior-equilibrium-e05.md)

## Proof depends on

- [Routh–Hurwitz criterion for cubic polynomials](../../../../Analysis/control-theory/feedback-stability-and-classical-design/routh-hurwitz-criterion-for-cubic-polynomials.md)
- [Local stability of the interior equilibrium E05](local-stability-of-the-interior-equilibrium-e05.md)

## Expansion

Linearizing at $E_{05}$ gives a cubic characteristic polynomial $\lambda^3 + a_2\lambda^2 + a_1\lambda + a_0$ with $a_0, a_2 > 0$, so stability is decided by the sign of $a_2a_1 - a_0$, and a simple pair of imaginary eigenvalues crosses the axis where it vanishes. The two values of $r_c/r_d$ above are the roots of $f(x) = x^2 - Bx + C$, and for $B^2 > 4C$ both lie strictly between $\alpha K_{v_{\min}}(1 - 1/N)$ and $\alpha K_{v_{\max}}(1 - 1/N)$, so $E_{05}$ exists there. So sustained mosquito–behavior oscillations can arise from the feedback alone, without seasonal forcing.

## Sources

- M. R. Rahman, C. Kottegoda and L. M. Stolerman, "Oscillatory Regimes in a Game-Theoretic Model for Mosquito Population Dynamics under Breeding Site Control", *Mathematical Biosciences* 402 (2026), 109831, Theorem 4, <https://doi.org/10.1016/j.mbs.2026.109831> (preprint arXiv:2601.05222).
