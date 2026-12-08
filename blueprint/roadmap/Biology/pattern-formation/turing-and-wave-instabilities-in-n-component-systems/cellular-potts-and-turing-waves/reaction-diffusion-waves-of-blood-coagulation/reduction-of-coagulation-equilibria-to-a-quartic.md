# Reduction of coagulation equilibria to a quartic

This page concerns the kinetics, without diffusion, of a reduced six-factor model of the blood coagulation cascade. It asks how the equilibria of this kinetic system can be found from one polynomial in the thrombin concentration, and how their stability can be read from that polynomial.

**Model.** Let $u = (T, U_5, U_8, U_9, U_{10}, U_{11})$ be the concentrations of thrombin and of activated factors V, VIII, IX, X and XI in plasma, all diffusing with the same coefficient $D > 0$. After quasi-equilibrium reduction of the complexes [Va, Xa] and [VIIIa, IXa] and first-order approximation of activation reactions, the coagulation cascade becomes

$$
\begin{aligned}
\partial_t T &= D\,\Delta T + \Big(k_2 U_{10} + \overline{k_2}\,\frac{k_{510}}{h_{510}}\,U_{10} U_5\Big)\Big(1 - \frac{T}{T_0}\Big) - h_2 T,\\
\partial_t U_5 &= D\,\Delta U_5 + k_5 T - h_5 U_5, \qquad \partial_t U_8 = D\,\Delta U_8 + k_8 T - h_8 U_8,\\
\partial_t U_9 &= D\,\Delta U_9 + k_9 U_{11} - h_9 U_9, \qquad \partial_t U_{11} = D\,\Delta U_{11} + k_{11} T - h_{11} U_{11},\\
\partial_t U_{10} &= D\,\Delta U_{10} + k_{10} U_9 + \overline{k_{10}}\,\frac{k_{89}}{h_{89}}\,U_9 U_8 - h_{10} U_{10},
\end{aligned}
$$

with positive rate constants $k_i, h_i$ (including $\overline{k_2}$, $\overline{k_{10}}$, $k_{510}$, $h_{510}$, $k_{89}$, $h_{89}$) and prothrombin level $T_0$. Writing it as $\partial_t u = D\Delta u + F(u)$, the system is **monotone** (quasi-monotone): $\partial F_i / \partial u_j \ge 0$ for all $i \ne j$ in the relevant region $0 \le T \le T_0$. Its kinetic system is $u' = F(u)$. On this page the kinetic system is considered on the states with a nonnegative thrombin concentration: an equilibrium of $u' = F(u)$ is a point $u \in \mathbb{R}^6$ whose first component $T$ satisfies $T \ge 0$ and with $F(u) = 0$. For an equilibrium $u^*$, $F'(u^*)$ is the Jacobian matrix of $F$ at $u^*$. Because its off-diagonal entries are nonnegative, it has a real eigenvalue whose real part is the largest among its eigenvalues; this is its principal eigenvalue.

**The quartic.** Set

$$
\varphi_{10}(T) = \frac{k_9 k_{11}}{h_{10} h_9 h_{11}}\Big(k_{10} T + \overline{k_{10}}\,\frac{k_{89}}{h_{89}}\,\frac{k_8}{h_8}\,T^2\Big), \qquad
P(T) = T_0\Big[h_2 T - \Big(k_2 + \overline{k_2}\,\frac{k_{510}}{h_{510}}\,\frac{k_5}{h_5}\,T\Big)\varphi_{10}(T)\Big(1 - \frac{T}{T_0}\Big)\Big],
$$

so that $-P(T)/T_0$ is the thrombin reaction rate with $U_5 = \tfrac{k_5}{h_5}T$ and $U_{10} = \varphi_{10}(T)$. Expanded, $P(T) = aT^4 + bT^3 + cT^2 + dT$, with coefficients $a, b, c, d$ explicit in the rate constants and

$$
a = \frac{\overline{k_{10}}\,k_{89}\,k_8\,\overline{k_2}\,k_5\,k_{510}\,k_9\,k_{11}}{h_{89}\,h_8\,h_5\,h_{10}\,h_{510}\,h_9\,h_{11}} > 0 .
$$

$P'$ is the derivative of $P$.

**Theorem.** Equilibria of $u' = F(u)$ are in one-to-one correspondence with the roots $T^* \ge 0$ of the quartic $P(T) = aT^4 + bT^3 + cT^2 + dT$, via $U_5 = \tfrac{k_5}{h_5}T$, $U_8 = \tfrac{k_8}{h_8}T$, $U_{11} = \tfrac{k_{11}}{h_{11}}T$, $U_9 = \tfrac{k_9 k_{11}}{h_9 h_{11}}T$, $U_{10} = \tfrac{k_9 k_{11}}{h_{10} h_9 h_{11}}\big(k_{10} T + \overline{k_{10}}\tfrac{k_{89}}{h_{89}}\tfrac{k_8}{h_8} T^2\big)$ at $T = T^*$. Let $u^*$ be the equilibrium that corresponds to $T^*$. The principal eigenvalue of $F'(u^*)$ is positive if and only if $P'(T^*) < 0$, and negative if and only if $P'(T^*) > 0$.

The source states the correspondence between all stationary points of $u' = F(u)$ and all stationary points of $\partial_t T = -P(T)$, without a sign restriction. This page counts only equilibria with $T \ge 0$, the range of concentrations, so both sides of the correspondence are restricted to $T \ge 0$. The source's (7) prints the formula for $U_{10}$ without the factor $k_8/h_8$. The factor follows from the $U_{10}$ equation with $U_8 = \tfrac{k_8}{h_8}T$, and the source's quartic coefficient carries it.

## Expansion

At an equilibrium every equation except the thrombin one is linear in its own variable, so all factors can be eliminated in terms of $T$, leaving $P(T) = 0$. For a monotone system the Jacobian $F'(u^*)$ is a Metzler matrix and its principal eigenvalue (Perron-Frobenius) has a positive eigenvector; comparing with the scalar reduced equation $\partial_t T = -P(T)$ shows that its sign is the sign of $-P'(T^*)$.

## Depends on

None.

## Proof depends on

- [Perron–Frobenius theorem for irreducible nonnegative matrices](../../../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius.md)

## Sources

- Tatiana Galochkina, Anass Bouchnita, Polina Kurbatova and Vitaly Volpert, "Reaction-diffusion waves of blood coagulation", arXiv (2016), Section 3.1, Theorem 1, <https://doi.org/10.48550/arXiv.1604.07635>.
