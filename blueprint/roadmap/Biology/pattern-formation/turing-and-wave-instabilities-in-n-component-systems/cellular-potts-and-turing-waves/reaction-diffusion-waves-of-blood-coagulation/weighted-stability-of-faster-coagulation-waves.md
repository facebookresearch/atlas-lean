# Weighted stability of faster coagulation waves

This page concerns the monotone thrombin fronts of a reduced six-factor reaction-diffusion model of blood coagulation in the monostable case that move faster than the minimal speed. It asks whether these fronts persist under small perturbations that are measured in a weighted norm.

**Model.** Let $u = (T, U_5, U_8, U_9, U_{10}, U_{11})$ be the concentrations of thrombin and of activated factors V, VIII, IX, X and XI in plasma, all diffusing with the same coefficient $D > 0$. After quasi-equilibrium reduction of the complexes [Va, Xa] and [VIIIa, IXa] and first-order approximation of activation reactions, the coagulation cascade becomes

$$
\begin{aligned}
\partial_t T &= D\,\Delta T + \Big(k_2 U_{10} + \overline{k_2}\,\frac{k_{510}}{h_{510}}\,U_{10} U_5\Big)\Big(1 - \frac{T}{T_0}\Big) - h_2 T,\\
\partial_t U_5 &= D\,\Delta U_5 + k_5 T - h_5 U_5, \qquad \partial_t U_8 = D\,\Delta U_8 + k_8 T - h_8 U_8,\\
\partial_t U_9 &= D\,\Delta U_9 + k_9 U_{11} - h_9 U_9, \qquad \partial_t U_{11} = D\,\Delta U_{11} + k_{11} T - h_{11} U_{11},\\
\partial_t U_{10} &= D\,\Delta U_{10} + k_{10} U_9 + \overline{k_{10}}\,\frac{k_{89}}{h_{89}}\,U_9 U_8 - h_{10} U_{10},
\end{aligned}
$$

with positive rate constants $k_i, h_i$ (including $\overline{k_2}$, $\overline{k_{10}}$, $k_{510}$, $h_{510}$, $k_{89}$, $h_{89}$) and prothrombin level $T_0$. Writing it as $\partial_t u = D\Delta u + F(u)$, the system is **monotone** (quasi-monotone): $\partial F_i / \partial u_j \ge 0$ for all $i \ne j$ in the relevant region $0 \le T \le T_0$. $|\cdot|$ is the Euclidean norm in $\mathbb{R}^6$.

**The quartic and its equilibria.** Set

$$
\varphi_{10}(T) = \frac{k_9 k_{11}}{h_{10} h_9 h_{11}}\Big(k_{10} T + \overline{k_{10}}\,\frac{k_{89}}{h_{89}}\,\frac{k_8}{h_8}\,T^2\Big), \qquad
P(T) = T_0\Big[h_2 T - \Big(k_2 + \overline{k_2}\,\frac{k_{510}}{h_{510}}\,\frac{k_5}{h_5}\,T\Big)\varphi_{10}(T)\Big(1 - \frac{T}{T_0}\Big)\Big].
$$

This is a quartic $P(T) = aT^4 + bT^3 + cT^2 + dT$ with $a > 0$, and $P'$ is its derivative. For a root $T \ge 0$ of $P$, the corresponding equilibrium of the kinetic system $u' = F(u)$ is $\big(T, \tfrac{k_5}{h_5}T, \tfrac{k_8}{h_8}T, \tfrac{k_9 k_{11}}{h_9 h_{11}}T, \varphi_{10}(T), \tfrac{k_{11}}{h_{11}}T\big)$, with components in the order of $u$. The root $T = 0$ gives the zero state $0$. Let $P(T^*) = 0$ for some $T^* > 0$ with $P'(0) \ne 0$, $P'(T^*) \ne 0$, and let $u^*$ be the corresponding equilibrium. The monostable case is the case where $P$ has no other positive root.

**The waves.** In one space variable $x \in \mathbb{R}$, a travelling wave is a solution $u(x,t) = w(x - ct)$ of $\partial_t u = D\Delta u + F(u)$, with profile $w$ and speed $c$. It connects $u^*$ to $0$ when $w(-\infty) = u^*$ and $w(+\infty) = 0$. In the monostable case, [Existence of coagulation travelling waves](existence-of-coagulation-travelling-waves.md) gives a monotonically decreasing travelling wave connecting $u^*$ to $0$ for every speed $c \ge c_0$, where $c_0$ is the minimal speed. The faster waves are these waves with speed $c > c_0$.

**Weighted norm and stability.** For an initial datum $u_0$, let $u(x,t)$ be the solution of $\partial_t u = D\Delta u + F(u)$ with $u(x,0) = u_0(x)$. For a continuous weight function $\mu \colon \mathbb{R} \to [1, \infty)$, the weighted norm of a perturbation $v \colon \mathbb{R} \to \mathbb{R}^6$ is $\|v\|_\mu = \sup_{x \in \mathbb{R}} \mu(x)\,|v(x)|$. The weight grows as $x \to +\infty$, where the wave tends to the unstable state $0$. A wave $w$ with speed $c$ is stable in this weighted norm when, for every $\eta > 0$, there is $\delta > 0$ such that $\|u_0 - w\|_\mu < \delta$ implies $\|u(\cdot + ct, t) - w\|_\mu < \eta$ for all $t \ge 0$. So small perturbations, measured in $\|\cdot\|_\mu$ in the frame that moves with the wave, stay small. The source names the weighted norm without writing out $\mu$, which comes from the cited theory of monotone systems.

**Theorem.** In the monostable case, faster waves are stable in weighted norms.

## Depends on

- [Existence of coagulation travelling waves](existence-of-coagulation-travelling-waves.md)

## Proof depends on

- [Existence of coagulation travelling waves](existence-of-coagulation-travelling-waves.md)

## Sources

- Tatiana Galochkina, Anass Bouchnita, Polina Kurbatova and Vitaly Volpert, "Reaction-diffusion waves of blood coagulation", arXiv (2016), Section 3.2, remarks following Theorem 2, <https://doi.org/10.48550/arXiv.1604.07635>.
- A. I. Volpert, V. A. Volpert and V. A. Volpert, *Traveling Wave Solutions of Parabolic Systems*, American Mathematical Society (1994).
