# General condition for stochastic synchronization

This page gives a sufficient condition for a noisy network of coupled oscillators to be stochastically synchronous at a given disturbance attenuation level. The condition is stated with a Lyapunov matrix, a linear bound on the oscillator nonlinearity and a coupling inequality.

**Network.** Consider $N$ coupled oscillators $x_i \in \mathbb R^n$,

$$dx_i = \Big[F(x_i) + \sum_{j=1}^N G_{ij} D x_j\Big]dt + v_i(t)\,dw_i(t),\qquad i = 1,\dots,N, \tag{1}$$

where $F : \mathbb R^n \to \mathbb R^n$ gives the dynamics of an individual oscillator. Here $D \in \mathbb R^{n\times n}$ is the inner coupling matrix. The coupling matrix $G$ has $G_{ij} \ge 0$ for $i \ne j$ and $G_{ii} = -\sum_{j\ne i} G_{ij}$. The noise intensities are $v_i \in L^2[0,\infty)$, and the $w_i$ are independent scalar Wiener processes. Let $U$ be a symmetric irreducible combination matrix with zero row sums and nonpositive off-diagonal entries.

For $\gamma > 0$, network (1) is stochastically synchronous with attenuation $\gamma$ as in [Stochastic synchronization with attenuation](stochastic-synchronization-with-attenuation.md). This means that it synchronizes asymptotically when $v_i \equiv 0$, and that from identical initial conditions $\sum_{i<j}(-U_{ij})\,\|x_i - x_j\|_{E_2}^2 < \gamma \sum_i \|v_i\|_2^2$ for all nonzero $v$. Here $\|z\|_{E_2}^2 = \mathbb E\int_0^\infty |z|^2\,dt$ and $\|v_i\|_2^2 = \int_0^\infty |v_i|^2\,dt$, with $|\cdot|$ the Euclidean norm.

In the statement, $P > 0$ means that $P$ is a real symmetric positive definite $n\times n$ matrix. A matrix inequality $M \le 0$ means that the symmetric matrix $M$ is negative semidefinite. The symbol $\otimes$ is the Kronecker product, and $I$ is the identity matrix of matching size. The vectors $y_1, y_2$ range over $\mathbb R^n$.

**Theorem.** If there are $P > 0$, $T \in \mathbb R^{n\times n}$ and $\rho > 0$ with

$$2(y_1-y_2)^{\mathsf T}P\big[F(y_1) - F(y_2) - T(y_1-y_2)\big] + \frac{\rho}{\gamma}|y_1-y_2|^2 < 0\quad (y_1 \ne y_2),$$

$$(U\otimes P)(G\otimes D + I\otimes T) + (G\otimes D + I\otimes T)^{\mathsf T}(U\otimes P) \le 0,\qquad U\otimes P \le \rho I, \tag{3}$$

then (1) is stochastically synchronous with attenuation $\gamma$.

## Depends on

- [Stochastic synchronization with attenuation](stochastic-synchronization-with-attenuation.md)

## Proof depends on

- [Itô's formula](../../../../../Probability/stochastic-calculus/it-s-formula/ito-formula.md)

## Expansion

With $V(x) = x^{\mathsf T}(U\otimes P)x$ and Itô's formula, the zero-row-sum structure of $U$ rewrites the drift term as $\sum_{i<j}(-U_{ij})\,2(x_i-x_j)^{\mathsf T}P(F(x_i)-F(x_j))$ plus the coupling term. The Itô correction is bounded by $\rho\sum_i|v_i|^2$ through $U\otimes P \le \rho I$. Conditions (3) then make $\mathbb E\int_0^t\big[\sum_{i<j}(-U_{ij})|x_i-x_j|^2 - \gamma\sum_i|v_i|^2\big]ds \le \mathbb E V(x(0)) = 0$.

## Sources

- C. Li, L. Chen, K. Aihara, "Stochastic synchronization of genetic oscillator networks", BMC Systems Biology 1:6 (2007), Results, 'Theoretical results', conditions (3), and Appendix C, <https://doi.org/10.1186/1752-0509-1-6>, PMCID PMC1839896.
