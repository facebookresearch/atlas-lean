# Coexistence window in an eco-epidemiological model with Allee effect and prey aggregation

**Model.** Susceptible prey $S$, infected prey $I$ and predators $P$ evolve by

$$\begin{aligned}
\dot S &= a_0 S\Big(1 - \frac{S+I}{K}\Big)(S - L) - d_0 S^r P - e_0 SI,\\
\dot I &= -a_1 I + e_0 SI - d_1 IP,\\
\dot P &= -a_2 P + d_2 S^r P + d_3 IP,
\end{aligned}$$

with all parameters other than $L$ positive, an Allee threshold $-K < L < K$ (a weak Allee effect for $L \le 0$, a strong one for $0 < L < K$), and an aggregation exponent $0 < r < 1$: susceptible prey form herds, so only a sublinear amount $S^r$ is exposed to predation. Infected prey do not reproduce and are caught at rate $d_1 P$.

**Theorem.**
1. Solutions with nonnegative initial data remain nonnegative. For a weak Allee effect ($-K < L \le 0$), if $d_0 \ge d_2$ and $d_1 \ge d_3$, solutions with nonnegative initial data are uniformly bounded: with $0 < \mu \le \min\{a_1, a_2\}$ and $Q = \sup_{S \ge 0}\big[a_0 S(1 - S/K)(S - L) + \mu S\big] < \infty$, $\limsup_{t\to\infty}\,(S + I + P)(t) \le Q/\mu$. For a strong Allee effect ($0 < L < K$) boundedness **can fail**, whatever the $d_i$: for example, with $a_0 = K = 1$, $L = 0.9$, $e_0 = 0.1$, and $a_1 = 0.05$, the invariant face $\{P = 0\}$ carries solutions with $I(t) \to \infty$ exponentially (see the correction below).
2. A coexistence equilibrium $E^* = (S^*, I^*, P^*)$ satisfies

$$I^* = \frac{a_2 - d_2 (S^*)^r}{d_3}, \qquad P^* = \frac{e_0 S^* - a_1}{d_1},$$

so both are positive exactly when

$$S_2 := \frac{a_1}{e_0} \;<\; S^* \;<\; S_3 := \Big(\frac{a_2}{d_2}\Big)^{1/r},$$

with $S^*$ a root of the remaining prey equation in this window. The number of such roots depends on the Allee threshold $L$.
3. *(Bifurcations in $L$.)* Write $W$ for the right-hand side of the system, $W_L = \partial W/\partial L$, and $\lambda^3 + \Omega_1(L)\lambda^2 + \Omega_2(L)\lambda + \Omega_3(L)$ for the characteristic polynomial of the Jacobian at $E^*$. For a bifurcation value $L_c$ at an equilibrium $E$ whose Jacobian has a simple zero eigenvalue and no other eigenvalue on the imaginary axis, let $U$ and $V$ be the corresponding right and left null vectors.
   - (Transcritical.) Let $E_2 = (a_1/e_0, I_2, 0)$ with $I_2 > 0$ be the predator-free equilibrium. If $L^{TC} \in (-K, K)$ is such a value at $E_2$ and $V^{\mathsf T}W_L(E_2, L^{TC}) = 0$, $V^{\mathsf T}[DW_L(E_2, L^{TC})U] \ne 0$ and $V^{\mathsf T}[D^2W(E_2, L^{TC})(U, U)] \ne 0$, then $E_2$ undergoes a transcritical bifurcation at $L = L^{TC}$.
   - (Hopf.) If $\Omega_1(L^H) > 0$, $\Omega_3(L^H) > 0$, $\Omega_1(L^H)\Omega_2(L^H) = \Omega_3(L^H)$ and $(\Omega_1\Omega_2)'(L^H) \ne \Omega_3'(L^H)$, then $E^*$ undergoes a Hopf bifurcation at $L = L^H$.
   - (Saddle-node.) If $\Omega_3(L^{SN}) = 0$, $L^{SN}$ is such a value at $E^*$, $V^{\mathsf T}W_L(E^*, L^{SN}) \ne 0$ and $V^{\mathsf T}[D^2W(E^*, L^{SN})(U, U)] \ne 0$, then $E^*$ undergoes a saddle-node bifurcation at $L = L^{SN}$.

   Without the sign conditions, $\Omega_1\Omega_2 = \Omega_3$ alone factors the cubic as $(\lambda + \Omega_1)(\lambda^2 + \Omega_2)$, which has real roots when $\Omega_2 < 0$.

## Expansion

Nonnegativity follows because each right-hand side vanishes on the corresponding coordinate face. For boundedness let $R = S + I + P$; then

$$\dot R + \mu R = a_0 S\Big(1 - \frac{S+I}{K}\Big)(S - L) + \mu S + (\mu - a_1)I + (\mu - a_2)P + (d_2 - d_0)S^rP + (d_3 - d_1)IP,$$

and the last four terms are $\le 0$ when $\mu \le \min\{a_1,a_2\}$, $d_0 \ge d_2$, $d_1 \ge d_3$ (predators convert no more biomass than they consume). The first term splits as $a_0 S(1 - S/K)(S - L) - \frac{a_0}{K}\,S\,I\,(S - L)$. If $L \le 0$ the second piece is $\le 0$, so $\dot R + \mu R \le Q$ and the bound follows by comparison.

**Correction to the source's boundedness theorem.** Theorem 3.2 of the source states that "all the solutions … of the model (1) with positive initial conditions are uniformly bounded if $d_0 > d_2$ and $d_1 > d_3$", for every Allee threshold $-K < L < K$. Its proof bounds $a_0 S\big(1 - \frac{S+I}{K}\big)(S - L) + \mu S$ by a quadratic in $S$ alone, which drops the term $-\frac{a_0}{K}SI(S - L)$, and it also assumes without proof that $L + K$ is an upper bound for $S$. When $0 < L$ and $S < L$ the dropped term equals $\frac{a_0}{K}SI(L - S) > 0$ and grows linearly in $I$, so the estimate fails. Counterexample: $a_0 = K = 1$, $L = 0.9$, $e_0 = 0.1$, $a_1 = 0.05$, any admissible values of the other parameters, and $P(0) = 0$, so $P \equiv 0$. Then $\dot S/S = a_0(1 - S/K)(S - L) + I\big(a_0(L - S)/K - e_0\big)$ equals $0.1I - 0.06 > 0$ at $S = 0.7$ and $-0.0075 - 0.05I < 0$ at $S = 0.85$ for $I \ge 1$, and $\dot I/I = e_0S - a_1 \ge 0.02$ for $S \ge 0.7$. So the region $\{0.7 \le S \le 0.85,\ I \ge 1,\ P = 0\}$ is forward invariant, and on it $I(t) \ge I(0)e^{0.02t} \to \infty$. By continuous dependence on initial data, solutions with $P(0) > 0$ small enough follow this one to arbitrarily large values of $R$, so no bound of the form $R(t) \le Q/\mu + R(0)e^{-\mu t}$ holds for positive data either. The page therefore restricts boundedness to $L \le 0$; whether every positive solution has a finite (data-dependent) $\limsup$ when $0 < L < K$ is left open. Setting $\dot I = 0$ and $\dot P = 0$ with $I, P > 0$ gives the linear expressions for $P^*$ and $I^*$ in terms of $S^*$, and positivity yields the window. Because $S^r$ has infinite derivative at $0$, the vector field is not Lipschitz on $\{S = 0\}$, which allows extinction in finite time when the Allee effect is strong; small $r$ (strong herding) shields susceptibles and can lower $S$ below $S_2 = a_1/e_0$, where $\dot I < 0$. The source illustrates this for one specific parameter set with a weak Allee effect and initial data converging to a stable coexistence state (its Theorem 6.1 and Figure 6): below a critical exponent $r^* \in (0,1)$ the infected prey go extinct, $I(t) \to 0$. This is an existence statement for that example, observed numerically, not a result for all parameters, and it is not part of the theorem above.

## Sources

- K. Antwi-Fordjour, Z. Overton and D. Lee, "Dynamics of Diseased-Impacted Prey Populations: Defense and Allee Effect Mechanisms", *The European Physical Journal Plus* 140(7) (2025), 675, Theorems 3.1, 3.2 (with the proof whose dropped term is corrected above), 4.4, 5.1–5.3 and 6.1, <https://doi.org/10.1140/epjp/s13360-025-06611-7> (preprint arXiv:2505.01952).
