# Linear constrained integrators for ACR ratios

This page looks at a ratio of two complex monomials in a mass-action system. It asks what value the ratio takes at steady states, and when a linear combination of species concentrations is a constrained integrator for that ratio.

Let a mass-action system have $d$ species, $m$ complexes $y_1,\dots,y_m \in \mathbb{Z}_{\ge 0}^d$ collected as the columns of $Y \in \mathbb{R}^{d\times m}$, and rate constants $\kappa$ with Laplacian $A(\kappa) \in \mathbb{R}^{m \times m}$, so that $\dot x = Y A(\kappa) \Lambda(x)$ with $\Lambda_k(x) = x^{y_k}$. Here $x^{y} = \prod_{l=1}^d x_l^{y_l}$. The number $\kappa_{kl} > 0$ is the rate constant of the reaction $y_k \to y_l$, and $\kappa_{kl} = 0$ if there is no such reaction. The Laplacian has entries $A(\kappa)_{kl} = \kappa_{lk}$ for $k \ne l$ and $A(\kappa)_{kk} = -\sum_{l} \kappa_{kl}$. A steady state is a vector $c \in \mathbb{R}^d_{\ge 0}$ with $Y A(\kappa)\Lambda(c) = 0$. A function of the state is *absolutely concentration robust* if it takes one and the same value at all the steady states considered, whatever the initial condition.

For complexes $y_i, y_j$ define

$$
\Gamma_{ij}(\kappa) = \big\{ \gamma \in \mathbb{R}^{d+1} : \big(A(\kappa)^\top Y^\top \,\big|\, e_i\big)\,\gamma = e_j \big\},
$$

where $e_n$ is the $n$th canonical basis vector of $\mathbb{R}^m$ and $(M\,|\,v)$ is the matrix $M$ with the column $v$ added on the right. Let $\hat\Gamma_{ij}(\kappa)$ be the projection of $\Gamma_{ij}(\kappa)$ onto the first $d$ coordinates, and write $\gamma_{d+1}$ for the last coordinate of $\gamma$. A function $\phi$ is a *constrained integrator* for the output $x^{y_j - y_i}$ with set point $\bar q$ if $\frac{d}{dt}\phi(x(t)) = r(x(t))\,(x(t)^{y_j-y_i} - \bar q)$ for some function $r$. For a vector of real coefficients $\beta = (\beta_1,\dots,\beta_d) \in \mathbb{R}^d$, the linear function $\phi(x) = \sum_{k=1}^d \beta_k x_k$ is considered.

**Theorem.** If $\hat\Gamma_{ij}(\kappa) \ne \emptyset$ and $\gamma \in \Gamma_{ij}(\kappa)$, then every steady state $c$ with $c^{y_i} \ne 0$ satisfies $c^{y_j - y_i} = \gamma_{d+1}$: the monomial ratio $x^{y_j-y_i}$ is absolutely concentration robust. Moreover, $\phi(x) = \sum_k \beta_k x_k$ satisfies

$$
\frac{d}{dt}\phi(x(t)) = x(t)^{y_i}\big(x(t)^{y_j - y_i} - \gamma_{d+1}\big)
$$

for every initial condition if and only if $(\beta, \gamma_{d+1}) \in \Gamma_{ij}(\kappa)$. If moreover some steady state $c$ has $c^{y_i} > 0$, then every element of $\Gamma_{ij}(\kappa)$ has last coordinate $c^{y_j - y_i}$, so this condition is equivalent to $\beta \in \hat\Gamma_{ij}(\kappa)$. Without such a steady state, the "if" direction of this last form can fail. For example, take the reactions $X_1 \to 2X_1$ and $X_2 \to 2X_2$ with rate constants $\kappa_1$ and $\kappa_2$, and take $y_i = X_1$, $y_j = X_2$, $\gamma = (0, 1/\kappa_2, 0)$ and $\beta = (1, 1/\kappa_2) \in \hat\Gamma_{ij}(\kappa)$. Then one gets $\frac{d}{dt}\phi(x) = \kappa_1 x_1 + x_2$ rather than $x_2$.

## Expansion

For $\gamma \in \Gamma_{ij}(\kappa)$ with projection $\hat\gamma$, $\hat\gamma^\top Y A(\kappa) = e_j^\top - \gamma_{d+1} e_i^\top$, so $\frac{d}{dt}\langle \hat\gamma, x\rangle = \Lambda_j(x) - \gamma_{d+1}\Lambda_i(x)$, which vanishes at a steady state only if $x^{y_j - y_i} = \gamma_{d+1}$. The set $\Gamma_{ij}(\kappa)$ is computed by symbolic linear algebra, which also yields the ACR value in closed form. This exhibits the hidden integral-feedback structure behind absolute concentration robustness in biochemical networks such as the EnvZ–OmpR osmoregulation system.

## Sources

- Daniele Cappelletti, Ankit Gupta and Mustafa Khammash, *A hidden integral structure endows Absolute Concentration Robust systems with resilience to dynamical concentration disturbances*, arXiv:1910.05531, Theorem 4.2 (Section 4), Theorem D.2 (Appendix D) and Proposition C.2 (Appendix C). <https://doi.org/10.48550/arXiv.1910.05531> Published version: Journal of The Royal Society Interface 17 (2020) 20200437, <https://doi.org/10.1098/rsif.2020.0437>.
