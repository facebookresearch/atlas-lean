# Stability of the bistable coagulation wave

This page concerns the thrombin front of a reduced, monotone six-factor reaction-diffusion model of blood coagulation in the bistable case. It asks whether solutions that start from front-like initial data, large enough on one side and small enough on the other, approach this front as time grows.

**Model.** Let $u = (T, U_5, U_8, U_9, U_{10}, U_{11})$ be the concentrations of thrombin and of activated factors V, VIII, IX, X and XI in plasma, all diffusing with the same coefficient $D > 0$. After quasi-equilibrium reduction of the complexes [Va, Xa] and [VIIIa, IXa] and first-order approximation of activation reactions, the coagulation cascade becomes

$$
\begin{aligned}
\partial_t T &= D\,\Delta T + \Big(k_2 U_{10} + \overline{k_2}\,\frac{k_{510}}{h_{510}}\,U_{10} U_5\Big)\Big(1 - \frac{T}{T_0}\Big) - h_2 T,\\
\partial_t U_5 &= D\,\Delta U_5 + k_5 T - h_5 U_5, \qquad \partial_t U_8 = D\,\Delta U_8 + k_8 T - h_8 U_8,\\
\partial_t U_9 &= D\,\Delta U_9 + k_9 U_{11} - h_9 U_9, \qquad \partial_t U_{11} = D\,\Delta U_{11} + k_{11} T - h_{11} U_{11},\\
\partial_t U_{10} &= D\,\Delta U_{10} + k_{10} U_9 + \overline{k_{10}}\,\frac{k_{89}}{h_{89}}\,U_9 U_8 - h_{10} U_{10},
\end{aligned}
$$

with positive rate constants $k_i, h_i$ (including $\overline{k_2}$, $\overline{k_{10}}$, $k_{510}$, $h_{510}$, $k_{89}$, $h_{89}$) and prothrombin level $T_0$. Writing it as $\partial_t u = D\Delta u + F(u)$, the system is **monotone** (quasi-monotone): $\partial F_i / \partial u_j \ge 0$ for all $i \ne j$ in the relevant region $0 \le T \le T_0$. Inequalities between vectors of $\mathbb{R}^6$ hold componentwise, and $|\cdot|$ is the Euclidean norm in $\mathbb{R}^6$.

**The quartic and its equilibria.** Set

$$
\varphi_{10}(T) = \frac{k_9 k_{11}}{h_{10} h_9 h_{11}}\Big(k_{10} T + \overline{k_{10}}\,\frac{k_{89}}{h_{89}}\,\frac{k_8}{h_8}\,T^2\Big), \qquad
P(T) = T_0\Big[h_2 T - \Big(k_2 + \overline{k_2}\,\frac{k_{510}}{h_{510}}\,\frac{k_5}{h_5}\,T\Big)\varphi_{10}(T)\Big(1 - \frac{T}{T_0}\Big)\Big].
$$

This is a quartic $P(T) = aT^4 + bT^3 + cT^2 + dT$ with $a > 0$, and $P'$ is its derivative. For a root $T \ge 0$ of $P$, the corresponding equilibrium of the kinetic system $u' = F(u)$ is $\big(T, \tfrac{k_5}{h_5}T, \tfrac{k_8}{h_8}T, \tfrac{k_9 k_{11}}{h_9 h_{11}}T, \varphi_{10}(T), \tfrac{k_{11}}{h_{11}}T\big)$, with components in the order of $u$. The root $T = 0$ gives the zero state $0$. Let $P(T^*) = 0$ for some $T^* > 0$ with $P'(0) \ne 0$, $P'(T^*) \ne 0$, and let $u^*$ be the corresponding equilibrium. The bistable case is the case where $P$ has exactly one more positive root $T_1$ in $(0, T^*)$. Then $u_1$ is the equilibrium that corresponds to $T_1$, and $0 < u_1 < u^*$.

**The wave.** In one space variable $x \in \mathbb{R}$, a travelling wave is a solution $u(x,t) = w(x - ct)$ of $\partial_t u = D\Delta u + F(u)$, with profile $w$ and speed $c$. It connects $u^*$ to $0$ when $w(-\infty) = u^*$ and $w(+\infty) = 0$. In the bistable case, [Existence of coagulation travelling waves](existence-of-coagulation-travelling-waves.md) gives a monotonically decreasing travelling wave $w$ connecting $u^*$ to $0$ for a unique speed $c$. This is the wave of this page.

**Global asymptotic stability.** For an initial datum $u_0$, let $u(x,t)$ be the solution of $\partial_t u = D\Delta u + F(u)$ with $u(x,0) = u_0(x)$. The wave is globally asymptotically stable when the following holds for every initial datum $u_0$ with $0 \le u_0(x) \le u^*$ for all $x$, $\liminf_{x \to -\infty} u_0(x) > u_1$ and $\limsup_{x \to +\infty} u_0(x) < u_1$: there is a shift $h \in \mathbb{R}$ with $\sup_x |u(x,t) - w(x - ct - h)| \to 0$ as $t \to \infty$. The source uses this notion from the cited theory of monotone systems and does not restate it.

**Theorem.** In the bistable case the wave is globally asymptotically stable.

## Expansion

Biologically the bistable case is the relevant one: a sub-threshold perturbation decays, while a sufficient one triggers a thrombin front whose speed sets the rate of clot growth.

## Depends on

- [Existence of coagulation travelling waves](existence-of-coagulation-travelling-waves.md)

## Proof depends on

- [Existence of coagulation travelling waves](existence-of-coagulation-travelling-waves.md)

## Sources

- Tatiana Galochkina, Anass Bouchnita, Polina Kurbatova and Vitaly Volpert, "Reaction-diffusion waves of blood coagulation", arXiv (2016), Section 3.2, remarks following Theorem 2, <https://doi.org/10.48550/arXiv.1604.07635>.
- A. I. Volpert, V. A. Volpert and V. A. Volpert, *Traveling Wave Solutions of Parabolic Systems*, American Mathematical Society (1994).
