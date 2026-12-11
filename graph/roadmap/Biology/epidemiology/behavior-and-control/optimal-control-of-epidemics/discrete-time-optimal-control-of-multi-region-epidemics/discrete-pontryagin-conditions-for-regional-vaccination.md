# Discrete Pontryagin conditions for regional vaccination in a multi-region SIR model

**Model.** Regions $\Omega_1, \dots, \Omega_p$ have populations $N^j = S_i^j + I_i^j + R_i^j$ at time steps $i = 0, 1, \dots, N$. Infection in $\Omega_j$ is driven by infectives of every region, with coefficients $\beta_{jk} \ge 0$, under standard incidence; $d_j$ is the common birth and death rate and $\gamma_j$ the recovery rate. A vaccination control $u_i^j \in [u_{\min}^j, u_{\max}^j] \subset (0, 1)$ moves susceptibles to the removed class:

$$\begin{aligned}
S_{i+1}^j &= S_i^j - \sum_{k=1}^{p} \beta_{jk} \frac{I_i^k}{N^j} S_i^j + d_j (N^j - S_i^j) - u_i^j S_i^j,\\
I_{i+1}^j &= I_i^j + \sum_{k=1}^{p} \beta_{jk} \frac{I_i^k}{N^j} S_i^j - (\gamma_j + d_j) I_i^j,\\
R_{i+1}^j &= R_i^j + \gamma_j I_i^j - d_j R_i^j + u_i^j S_i^j .
\end{aligned}$$

Here $p$ and $N$ are natural numbers, and a region $j$ is fixed. Its initial state satisfies $S_0^j + I_0^j + R_0^j = N^j$. Initial compartment values, prescribed infectives, demographic and recovery rates, and population parameters range over $\mathbb{R}$, subject to this initial-total identity; real division is total, with $a/0 = 0$. No additional state inequality constraints are imposed.

Summing the three equations shows that $N^j$ is constant in time.

**Control problem.** For a region $j$, with the infectives $I_i^k$ of the other regions $k \ne j$ taken as given, and for weights $\alpha_j^I, \alpha_j^R, A_j > 0$, minimize

$$J_j(u^j) = \alpha_j^I I_N^j - \alpha_j^R R_N^j + \sum_{i=1}^{N-1} \Bigl( \alpha_j^I I_i^j - \alpha_j^R R_i^j + \frac{A_j}{2} (u_i^j)^2 \Bigr)$$

over admissible sequences $u^j = (u_0^j, \dots, u_{N-1}^j)$. The interval is nonempty: $u_{\min}^j \le u_{\max}^j$. In this regional problem, $I_i^k = e_i^k$ for $k \ne j$, while $I_i^j$ is the current regional infective state; any supplied $e_i^j$ is ignored. Controls and costates are represented by sequences on $\mathbb{N}$, with constraints only at the displayed times. Ranges $1 \le i < N$ and the running sum are empty when $N \le 1$.

Because the state space is finite-dimensional and the control set compact, an optimal control exists.

**Necessary conditions.** With the Hamiltonian, for $i = 1, \dots, N - 1$,

$$H_i^j = \alpha_j^I I_i^j - \alpha_j^R R_i^j + \frac{A_j}{2} (u_i^j)^2 + \zeta_{1,i+1}^j S_{i+1}^j + \zeta_{2,i+1}^j I_{i+1}^j + \zeta_{3,i+1}^j R_{i+1}^j ,$$

where $S_{i+1}^j, I_{i+1}^j, R_{i+1}^j$ stand for the right-hand sides of region $j$'s equations, with the other regions' infectives given, every optimal $(u^{j\ast}, S^{j\ast}, I^{j\ast}, R^{j\ast})$ admits costates $\zeta_{k,i}^j$, $i = 1, \dots, N$, satisfying the backward recursions

$$\zeta_{1,i}^j = \frac{\partial H_i^j}{\partial S_i^j}, \qquad \zeta_{2,i}^j = \frac{\partial H_i^j}{\partial I_i^j}, \qquad \zeta_{3,i}^j = \frac{\partial H_i^j}{\partial R_i^j}, \qquad i = 1, \dots, N - 1,$$

with transversality conditions $\zeta_{1,N}^j = 0$, $\zeta_{2,N}^j = \alpha_j^I$, $\zeta_{3,N}^j = -\alpha_j^R$, and the optimal control is

$$u_i^{j\ast} = \min\Bigl\{ \max\Bigl\{ u_{\min}^j,\ \frac{(\zeta_{1,i+1}^j - \zeta_{3,i+1}^j)\, S_i^{j\ast}}{A_j} \Bigr\},\ u_{\max}^j \Bigr\}, \qquad i = 1, \dots, N - 1 .$$

The population parameter $N^j$ is held fixed in these partial derivatives. The costate equations are (9)–(11) with the sign that makes (12) the first-order condition of (7), $\zeta_i = \partial H_i/\partial x_i$, where the source prints $\zeta_i = -\partial H_i/\partial x_i$.

## Expansion

The Hamiltonian is strictly convex in $u_i^j$ with $\partial H_i^j / \partial u_i^j = A_j u_i^j - (\zeta_{1,i+1}^j - \zeta_{3,i+1}^j) S_i^j$, so the unconstrained minimizer is $(\zeta_{1,i+1}^j - \zeta_{3,i+1}^j) S_i^j / A_j$ and projecting onto the admissible interval gives the formula. The costate difference $\zeta_1 - \zeta_3$ is the marginal value of moving one person from susceptible to removed at the next step, so vaccination is intense when many susceptibles remain and the shadow cost of a susceptible is high. The terminal costates are the gradients of the terminal cost $\alpha_j^I I_N - \alpha_j^R R_N$. The optimality system (forward states, backward costates, projected control) is solved by forward–backward sweeps; the same construction extends to a travel-blocking control that reduces the cross-regional coefficients $\beta_{jk}$, $k \ne j$.

Derived here, not stated in the source: two consequences of this setting. First, the projection formula fails at $i = 0$. Under the objective above, $J_j$ depends on $u_0^j$ only through $S_1^j$ and $R_1^j$, with $\partial J_j/\partial u_0^j = -(\zeta_{1,1}^j - \zeta_{3,1}^j) S_0^j$ and no term $A_j u_0^j$, so an optimal $u_0^j$ is at an endpoint whenever $(\zeta_{1,1}^j - \zeta_{3,1}^j) S_0^j \ne 0$: $u_{\max}^j$ when it is positive and $u_{\min}^j$ when it is negative. For instance, take one region, $p = 1$, with $N = 2$, $N^1 = 1$, $(S_0^1, I_0^1, R_0^1) = (\tfrac12, \tfrac1{10}, \tfrac25)$, $\beta_{11} = \tfrac12$, $d_1 = \tfrac1{100}$, $\gamma_1 = \tfrac1{10}$, $\alpha_1^I = \alpha_1^R = 1$, $A_1 = 10$ and $u_i^1 \in [\tfrac1{100}, \tfrac9{10}]$. Then $I_1^1 = \tfrac{57}{500}$ for every control, the costates give $\zeta_{1,1}^1 - \zeta_{3,1}^1 = \beta_{11} I_1^1 - u_1^1 + \tfrac{199}{100} \ge \tfrac{1147}{1000}$ for every admissible $u_1^1$, so $J_1$ decreases strictly in $u_0^1$, and the optimum is $u_0^1 = \tfrac9{10}$, with $S_1^1 = \tfrac3{100}$ and $u_1^1 = \tfrac1{100}$. There the projection formula at $i = 0$ gives $(\zeta_{1,1}^1 - \zeta_{3,1}^1) S_0^1 / A_1 = \tfrac{2037}{20000} \approx 0.102$, not $\tfrac9{10}$. Second, the conditions are those of region $j$'s problem with the other regions' infectives given. In the coupled problem, where $u^j$ also changes those infectives through $\beta_{kj}$, $k \ne j$, the derivative of $J_j$ in $u_i^j$ gains a cross-region term, and the conditions fail in general. For instance, take two regions, $N = 6$, $N^1 = N^2 = 1$, initial states $(\tfrac9{10}, \tfrac1{10}, 0)$ and $(1, 0, 0)$, all $\beta_{jk} = \tfrac12$, $d_j = \tfrac1{100}$, $\gamma_j = \tfrac1{10}$, $\alpha_1^I = 1$, $\alpha_1^R = \tfrac1{10}$, $A_1 = 1$, $u^2 \equiv \tfrac1{10}$ and $u_i^1 \in [0.01, 0.9]$. Computed numerically, the optimum of region $1$'s cost in the coupled model has $u_1^1 \approx 0.0713$, inside the interval, where $A_1 u_1^1 - (\zeta_{1,2}^1 - \zeta_{3,2}^1) S_1^1 \approx 1.5 \cdot 10^{-4} \ne 0$.

## Sources

- O. Zakary, M. Rachik, I. Elmouki, "On the analysis of a multi-regions discrete SIR epidemic model: an optimal control approach", International Journal of Dynamics and Control 5 (2017) 917–930, Section 2 (Eqs. (1)–(3)), Section 3.1 (Eqs. (4)–(6)) and Section 3.2 (Eqs. (7)–(12), Theorems 3.2.1 and 3.2.2), <https://doi.org/10.1007/s40435-016-0233-2> (PMC7133609).
