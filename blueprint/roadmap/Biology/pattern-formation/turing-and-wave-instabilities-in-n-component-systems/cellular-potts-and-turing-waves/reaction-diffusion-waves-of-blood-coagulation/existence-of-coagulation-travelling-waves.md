# Existence of coagulation travelling waves

This page concerns travelling fronts of thrombin and activated factors in a reduced, monotone six-factor reaction-diffusion model of blood coagulation. It asks for which speeds a monotone front from a positive equilibrium to the zero state exists, depending on the positive roots of a quartic polynomial in the thrombin concentration.

**Model.** Let $u = (T, U_5, U_8, U_9, U_{10}, U_{11})$ be the concentrations of thrombin and of activated factors V, VIII, IX, X and XI in plasma, all diffusing with the same coefficient $D > 0$. After quasi-equilibrium reduction of the complexes [Va, Xa] and [VIIIa, IXa] and first-order approximation of activation reactions, the coagulation cascade becomes

$$
\begin{aligned}
\partial_t T &= D\,\Delta T + \Big(k_2 U_{10} + \overline{k_2}\,\frac{k_{510}}{h_{510}}\,U_{10} U_5\Big)\Big(1 - \frac{T}{T_0}\Big) - h_2 T,\\
\partial_t U_5 &= D\,\Delta U_5 + k_5 T - h_5 U_5, \qquad \partial_t U_8 = D\,\Delta U_8 + k_8 T - h_8 U_8,\\
\partial_t U_9 &= D\,\Delta U_9 + k_9 U_{11} - h_9 U_9, \qquad \partial_t U_{11} = D\,\Delta U_{11} + k_{11} T - h_{11} U_{11},\\
\partial_t U_{10} &= D\,\Delta U_{10} + k_{10} U_9 + \overline{k_{10}}\,\frac{k_{89}}{h_{89}}\,U_9 U_8 - h_{10} U_{10},
\end{aligned}
$$

with positive rate constants $k_i, h_i$ (including $\overline{k_2}$, $\overline{k_{10}}$, $k_{510}$, $h_{510}$, $k_{89}$, $h_{89}$) and prothrombin level $T_0$. Writing it as $\partial_t u = D\Delta u + F(u)$, the system is **monotone** (quasi-monotone): $\partial F_i / \partial u_j \ge 0$ for all $i \ne j$ in the relevant region $0 \le T \le T_0$.

**The quartic.** Set

$$
\varphi_{10}(T) = \frac{k_9 k_{11}}{h_{10} h_9 h_{11}}\Big(k_{10} T + \overline{k_{10}}\,\frac{k_{89}}{h_{89}}\,\frac{k_8}{h_8}\,T^2\Big), \qquad
P(T) = T_0\Big[h_2 T - \Big(k_2 + \overline{k_2}\,\frac{k_{510}}{h_{510}}\,\frac{k_5}{h_5}\,T\Big)\varphi_{10}(T)\Big(1 - \frac{T}{T_0}\Big)\Big].
$$

This is a quartic $P(T) = aT^4 + bT^3 + cT^2 + dT$ with $a > 0$, and $P'$ is its derivative.

**Equilibria.** For a root $T^* > 0$ of $P$, the corresponding equilibrium of the kinetic system $u' = F(u)$ is $u^* = (T^*, U_5^*, U_8^*, U_9^*, U_{10}^*, U_{11}^*)$ with $U_5^* = \tfrac{k_5}{h_5}T^*$, $U_8^* = \tfrac{k_8}{h_8}T^*$, $U_{11}^* = \tfrac{k_{11}}{h_{11}}T^*$, $U_9^* = \tfrac{k_9 k_{11}}{h_9 h_{11}}T^*$ and $U_{10}^* = \varphi_{10}(T^*)$. The zero state $0$ is the equilibrium for the root $T = 0$.

**Travelling waves.** In one space variable $x \in \mathbb{R}$, a travelling wave is a solution of $\partial_t u = D\Delta u + F(u)$ of the form $u(x,t) = w(x - ct)$, with profile $w$ and speed $c$. It is monotonically decreasing when every component of $w$ decreases, and $w(\pm\infty)$ are the limits of $w$ as its argument tends to $\pm\infty$. A wave connects $u^*$ to $0$ when $w(-\infty) = u^*$ and $w(+\infty) = 0$. In the monostable case, $c_0$ is the minimal speed of such waves.

**Theorem.** Let $P(T^*) = 0$ for some $T^* > 0$ with $P'(0) \ne 0$, $P'(T^*) \ne 0$, and let $u^*$ be the corresponding equilibrium. *Monostable case:* if $P$ has no other positive root, then for every $c \ge c_0$ (a minimal speed) there is a monotonically decreasing travelling wave $u(x,t) = w(x - ct)$ with $w(-\infty) = u^*$, $w(+\infty) = 0$. *Bistable case:* if $P$ has exactly one more positive root in $(0, T^*)$, there is a monotonically decreasing travelling wave connecting $u^*$ to $0$ for a unique speed $c$.

## Expansion

Since $a > 0$, the largest root $T^*$ has $P'(T^*) > 0$ and is stable, while $0$ is unstable when no root lies between and stable when one does. The general theory of travelling waves for monotone parabolic systems (comparison principle, Leray-Schauder degree and minimax speed representations) then yields the monostable half-line of speeds and the unique bistable speed. Biologically the bistable case is the relevant one: a sub-threshold perturbation decays, while a sufficient one triggers a thrombin front whose speed sets the rate of clot growth.

## Depends on

- [Reduction of coagulation equilibria to a quartic](reduction-of-coagulation-equilibria-to-a-quartic.md)

## Proof depends on

- [Reduction of coagulation equilibria to a quartic](reduction-of-coagulation-equilibria-to-a-quartic.md)

## Sources

- Tatiana Galochkina, Anass Bouchnita, Polina Kurbatova and Vitaly Volpert, "Reaction-diffusion waves of blood coagulation", arXiv (2016), Section 3.2, Theorem 2, <https://doi.org/10.48550/arXiv.1604.07635>.
- A. I. Volpert, V. A. Volpert and V. A. Volpert, *Traveling Wave Solutions of Parabolic Systems*, American Mathematical Society (1994).
