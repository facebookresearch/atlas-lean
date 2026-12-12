# Optimal space–time treatment in the reaction–diffusion SICA model

**Model.** On a bounded domain $\Omega \subset \mathbb{R}^2$ with $C^{2+\alpha}$ boundary and $Q = [0,T]\times\Omega$, the densities of susceptible ($S$), HIV-infected without AIDS symptoms ($I$), chronic HIV under treatment ($C$) and AIDS ($A$) individuals satisfy, with homogeneous Neumann boundary conditions,

$$\partial_t S = d_S\Delta S + \Lambda - \beta(I + \eta_C C + \eta_A A)S - \mu S + uI,$$

$$\partial_t I = d_I\Delta I + \beta(I + \eta_C C + \eta_A A)S - \xi_3 I + \gamma A + \omega C - uI,$$

$$\partial_t C = d_C\Delta C + \phi I - \xi_2 C, \qquad \partial_t A = d_A\Delta A + \rho I - \xi_1 A,$$

where $\eta_C, \eta_A$ modify the infectiousness of chronic and AIDS individuals, $\phi, \rho, \gamma, \omega$ are treatment and default rates, $\xi_1, \xi_2, \xi_3$ are the total exit rates of the $A$, $C$, $I$ classes, and the control $u \in U_{ad} = \{u \in L^2(Q) : 0 \le u \le 1 \text{ a.e.}\}$ is a treatment intensity that moves infected individuals back to the susceptible class. With weights $a, b > 0$ the treatment program minimizes

$$J(z, u) = \int_\Omega\int_0^T a\, I(t,x)\, dt\, dx + \frac{b}{2}\|u\|^2_{L^2}, \qquad z = (S, I, C, A).$$

**Theorem.**

1. *(Well-posedness.)* For nonnegative parameters, $u \in U_{ad}$ and nonnegative initial data $z^0$ in the domain of the diffusion operator, the system has a unique global strong nonnegative solution $z \in W^{1,2}([0,T]; L^2(\Omega)^4)$ with each component in $L^2(0,T; H^2(\Omega)) \cap L^\infty(0,T; H^1(\Omega)) \cap L^\infty(Q)$, bounded by a constant independent of $u$.
2. *(Existence of an optimal treatment.)* The control problem admits an optimal pair $(z^*, u^*)$.
3. *(Sensitivities.)* The control-to-state map $u \mapsto z(u)$ is Gâteaux differentiable at $u^*$; the derivative $Z$ in direction $u$ solves the linearized system $\partial_t Z = \mathcal{M}Z + F(z^*,u^*)Z + u\,R(z^*)$, $Z(0) = 0$, where $\mathcal{M} = \mathrm{diag}(d_S\Delta, d_I\Delta, d_C\Delta, d_A\Delta)$ is the diffusion operator with homogeneous Neumann conditions, $F(z^*,u^*)$ the Jacobian of the reaction terms with respect to $z$ at $(z^*,u^*)$ (displayed in item 4), and $R(z^*) = (I^*, -I^*, 0, 0)^{\mathsf T}$ the derivative of the reaction terms with respect to $u$. (The source's Theorem 3 prints $R = (-z_2^*, z_2^*, 0, 0)^{\mathsf T}$; in its model the control enters as $+uI$ in the $S$ equation and $-uI$ in the $I$ equation, so the derivative is $(I^*, -I^*, 0, 0)^{\mathsf T}$, which is also the sign for which its proof of Theorem 5, $bu^* = -R^*p$, yields the printed formula below.)
4. *(Optimality condition.)* With $\Phi^* = I^* + \eta_C C^* + \eta_A A^*$, the Jacobian of item 3 is

$$F(z^*,u^*) = \begin{pmatrix} -\beta\Phi^* - \mu & -\beta S^* + u^* & -\beta\eta_C S^* & -\beta\eta_A S^* \\ \beta\Phi^* & \beta S^* - \xi_3 - u^* & \beta\eta_C S^* + \omega & \beta\eta_A S^* + \gamma \\ 0 & \phi & -\xi_2 & 0 \\ 0 & \rho & 0 & -\xi_1 \end{pmatrix},$$

and the adjoint system $-\partial_t p - \mathcal{M}p - F(z^*,u^*)^{\mathsf T}p = (0, a, 0, 0)^{\mathsf T}$ in $Q$ (the source's (6.1), where $D^*D\psi = (0, a, 0, 0)^{\mathsf T}$), that is,

$$
\begin{aligned}
-\partial_t p_1 &= d_S\Delta p_1 + \beta\Phi^*(p_2 - p_1) - \mu\,p_1,\\
-\partial_t p_2 &= d_I\Delta p_2 + (\beta S^* - u^*)(p_2 - p_1) - \xi_3\,p_2 + \phi\,p_3 + \rho\,p_4 + a,\\
-\partial_t p_3 &= d_C\Delta p_3 + \beta\eta_C S^*(p_2 - p_1) + \omega\,p_2 - \xi_2\,p_3,\\
-\partial_t p_4 &= d_A\Delta p_4 + \beta\eta_A S^*(p_2 - p_1) + \gamma\,p_2 - \xi_1\,p_4,
\end{aligned}
$$

with $\partial_\nu p_i = 0$ on $[0,T]\times\partial\Omega$ and $p(T,\cdot) = 0$, has a unique solution $p = (p_1, \dots, p_4) \in W^{1,2}([0,T]; L^2(\Omega)^4)$ (the source's Lemma 4). (The source's Theorem 3 prints the first two rows of $F$ as $(-\beta\Phi^* - \mu, 0, 0, 0)$ and $(\beta\Phi^*, -\xi_3, \omega, \gamma)$, dropping the derivatives of $\beta\Phi S$ in $I$, $C$, $A$ and of $\pm uI$ in $I$; the display is the full Jacobian, for which $Z$ of item 3 is the derivative of $u \mapsto z(u)$. The duality step of the source's proof of Theorem 5, $\int_0^T \langle D^*D\psi, Z\rangle\,dt = \int_0^T \langle R^{\mathsf T}p, v - u^*\rangle\,dt$, needs only that the adjoint uses the transpose of the same $F$ as the linearized system, so the formula below is unaffected.) The optimal treatment is

$$u^* = \min\Big(1,\ \max\Big(0,\ \frac{I^*(p_2 - p_1)}{b}\Big)\Big).$$

(The source's (6.2) writes the upper bound as $u_{\max}$, which it does not define; the admissible bound in $U_{ad}$ is $1$.)

## Depends on

- [Solution of the Kermack–McKendrick SIR system](../../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution.md)

## Expansion

Written as $z' = \mathcal{M}z + f(z, u)$, the diffusion part generates an analytic contraction semigroup on $L^2(\Omega)^4$ and the reaction part is locally Lipschitz; local strong solutions exist, and $L^\infty$ bounds independent of $u$ (from the total population, which obeys a linear inequality) extend them globally. Nonnegativity follows from the quasi-positivity of the reaction terms. For existence of an optimum, a minimizing sequence of controls is weakly compact in $L^2(Q)$, the uniform bounds give strong $L^2$ convergence of the states by Aubin–Lions, which passes to the limit in the bilinear terms $\beta I S$ and $u I$, and $J$ is weakly lower semicontinuous. Differentiating $J$ along $u^* + \epsilon v$ and using the adjoint to eliminate the state derivative gives $\int_Q (b u^* + I^*(p_1 - p_2))(v - u^*) \ge 0$ for all admissible $v$, whose pointwise projection onto $[0, 1]$ is the stated formula.

## Sources

- Houssine Zine, Abderrahim El Adraoui, Delfim F. M. Torres, "Mathematical analysis, forecasting and optimal control of HIV/AIDS spatiotemporal transmission with a reaction diffusion SICA model", AIMS Mathematics 7 (2022), 16519–16535, <https://doi.org/10.3934/math.2022904>. Published version of arXiv:2207.02527, cited next; locators there refer to the arXiv version.
- Houssine Zine, Abderrahim El Adraoui, Delfim F. M. Torres, "Mathematical Analysis, Forecasting and Optimal Control of HIV/AIDS Spatiotemporal Transmission with a Reaction Diffusion SICA Model", arXiv (2022). Section 3 (model), Theorems 1, 2, 3, 5, Lemma 4. <https://doi.org/10.48550/arXiv.2207.02527>
