# LMI condition for Lur'e genetic oscillators

This page considers networks of coupled genetic oscillators in Lur'e form, where each oscillator is a linear part plus Hill-type nonlinearities that satisfy sector conditions. It asks for a condition that can be checked numerically and that ensures stochastic synchronization of such networks under additive noise.

**Network.** Consider $N$ coupled oscillators $x_i \in \mathbb R^n$,

$$dx_i = \Big[F(x_i) + \sum_{j=1}^N G_{ij} D x_j\Big]dt + v_i(t)\,dw_i(t),\qquad i = 1,\dots,N, \tag{1}$$

where $F$ gives the dynamics of an individual oscillator. Here $D \in \mathbb R^{n\times n}$ is the inner coupling matrix. The coupling matrix $G$ has $G_{ij} \ge 0$ for $i \ne j$ and $G_{ii} = -\sum_{j\ne i} G_{ij}$. The noise intensities are $v_i \in L^2[0,\infty)$, and the $w_i$ are independent scalar Wiener processes. Let $U$ be a symmetric irreducible combination matrix with zero row sums and nonpositive off-diagonal entries.

For $\gamma > 0$, stochastic synchronization with attenuation $\gamma$ is as in [Stochastic synchronization with attenuation](stochastic-synchronization-with-attenuation.md). The network synchronizes asymptotically when $v_i \equiv 0$, and from identical initial conditions $\sum_{i<j}(-U_{ij})\,\|x_i - x_j\|_{E_2}^2 < \gamma \sum_i \|v_i\|_2^2$ for all nonzero $v$. Here $\|z\|_{E_2}^2 = \mathbb E\int_0^\infty |z|^2\,dt$ and $\|v_i\|_2^2 = \int_0^\infty |v_i|^2\,dt$.

**Lur'e oscillators.** In (5) below, $y \in \mathbb R^n$ holds the concentrations of proteins, RNAs and chemical complexes, and $A, B_1, B_2 \in \mathbb R^{n\times n}$. The vectors are $f = (f_1,\dots,f_n)^{\mathsf T}$ and $g = (g_1,\dots,g_n)^{\mathsf T}$. The constants $\beta_{1i}, \beta_{2i} > 0$ are thresholds, and $H_{1i}, H_{2i}$ are Hill coefficients. The sector bounds are $k_{1i}, k_{2i} \ge 0$. The noisy network of oscillators (5) is network (1) with $F(y) = Ay + B_1 f(y) - B_2 g(y) + B_2$. The matrices $\Lambda_l = \mathrm{diag}(\lambda_{l1},\dots,\lambda_{ln})$ are diagonal. $P > 0$ means symmetric positive definite, and $M \le 0$ means negative semidefinite. The symbol $\otimes$ is the Kronecker product, and $I$ is the identity of matching size.

**Proposition.** Suppose each oscillator has the form

$$\dot y = Ay + B_1 f(y) - B_2 g(y) + B_2, \tag{5}$$

where $f_i(y_i) = (y_i/\beta_{1i})^{H_{1i}}/(1 + (y_i/\beta_{1i})^{H_{1i}})$ and $g_i = 1 - 1/(1 + (y_i/\beta_{2i})^{H_{2i}})$ are Hill functions, so that the sector conditions $0 \le \frac{f_i(a)-f_i(b)}{a-b} \le k_{1i}$ and $0 \le \frac{g_i(a)-g_i(b)}{a-b} \le k_{2i}$ hold; put $K_l = \mathrm{diag}(k_{l1},\dots,k_{ln})$. If there are $P > 0$, diagonal $\Lambda_1,\Lambda_2 > 0$, $Q \in \mathbb R^{n\times n}$ and $\rho > 0$ with

$$\begin{bmatrix} PA + A^{\mathsf T}P - Q - Q^{\mathsf T} + \frac{\rho}{\gamma}I & PB_1 + K_1\Lambda_1 & -PB_2 + K_2\Lambda_2\\ B_1^{\mathsf T}P + K_1\Lambda_1 & -2\Lambda_1 & 0\\ -B_2^{\mathsf T}P + K_2\Lambda_2 & 0 & -2\Lambda_2\end{bmatrix} < 0,$$

$$(UG\otimes PD + U\otimes Q)^{\mathsf T} + (UG\otimes PD + U\otimes Q) \le 0,\qquad U\otimes P \le \rho I, \tag{8}$$

then the noisy network of oscillators (5) is stochastically synchronous with attenuation $\gamma$. For fixed $U$ these are linear matrix inequalities.

## Depends on

- [Stochastic synchronization with attenuation](stochastic-synchronization-with-attenuation.md)

## Proof depends on

- [General condition for stochastic synchronization](general-condition-for-stochastic-synchronization.md)

## Expansion

Choose $Q = PT$ and add the S-procedure terms $-2\sum_i \lambda_{li}\Delta f_i(\Delta f_i - k_{li}\Delta y_i) \ge 0$ from the sector conditions. This turns the nonlinear first inequality of the general condition (3) into the first LMI of (8). $\gamma$ enters (8) only through $\rho/\gamma$, and the conditions are homogeneous in $(P, \Lambda_1, \Lambda_2, Q, \rho)$. So one may fix $\rho = 1$ and maximize $1/\gamma$ subject to (8), which is an LMI problem. Minimizing $\gamma$ in this way gives a design rule for the coupling strength and topology that best attenuates noise.

## Sources

- C. Li, L. Chen, K. Aihara, "Stochastic synchronization of genetic oscillator networks", BMC Systems Biology 1:6 (2007), Proposition 1, <https://doi.org/10.1186/1752-0509-1-6>, PMCID PMC1839896.
