# Lubik-Schorfheide full set of indeterminate solutions

When a linear rational expectations model is indeterminate, every stable solution whose expectational errors load on the fundamental and sunspot shocks with constant coefficients is obtained by choosing an arbitrary matrix that loads fundamental shocks onto the free expectational errors and an arbitrary loading of a sunspot shock, given explicitly through a singular value decomposition. For general errors with bounded second moments, the free part is an arbitrary martingale difference with such moments.

**Setting.** Use the notation of the [Sims existence and uniqueness theorem](sims-gensys-existence-uniqueness.md) with a real ordered QZ decomposition: $Q$ and $Z$ are orthogonal, and the triangular matrices there may have $2\times2$ diagonal blocks for pairs of complex eigenvalues, so that $Q_1$ and $Q_2$ are real. Assume that the existence condition of that theorem holds, and let $r=\operatorname{rank}(Q_2\Pi)$ with compact singular value decomposition $Q_2\Pi=U_1D_{11}V_1^{\top}$, $D_{11}$ an invertible $r\times r$ diagonal matrix, $V_1\in\mathbb{R}^{k\times r}$, and $V_2\in\mathbb{R}^{k\times(k-r)}$ an orthonormal basis of $\ker(Q_2\Pi)$. Let $\zeta_t\in\mathbb{R}^p$ be a sunspot process with $\mathbb{E}_{t-1}\zeta_t=0$ and uniformly bounded second moments, independent of fundamentals. Consider only solutions whose expectational errors $\eta_t$ have uniformly bounded second moments too. (The stability of $y_t$ does not imply this, since the part of $\eta_t$ in $\ker\Pi$ has no effect on $y_t$: for $\Gamma_0=1$ and $\Gamma_1=\Psi=\Pi=0$ the solution $y_t=0$ goes with every martingale difference $\eta_t$, for example $t$ times a fair random sign that is drawn afresh and independently at each $t$.)

**Theorem (Lubik and Schorfheide 2003).** The expectational errors of these stable solutions that are linear in $(z_t,\zeta_t)$ with constant coefficients are exactly the processes

$$
\eta_t=\left(-V_1D_{11}^{-1}U_1^{\top}Q_2\Psi+V_2M_1\right)z_t+V_2M_\zeta\zeta_t ,
$$

with $M_1\in\mathbb{R}^{(k-r)\times l}$ and $M_\zeta\in\mathbb{R}^{(k-r)\times p}$ arbitrary. In the general adapted class replace $M_1z_t+M_\zeta\zeta_t$ by any square-integrable martingale-difference process with uniformly bounded second moments. This class is larger: for $y_t=\eta_t$ and two independent fair signs $z_t,\zeta_t$ it contains $\eta_t=z_t\zeta_t$. There are $k-r$ free error coordinates, but the dimension of their effective impact on the endogenous law is $\operatorname{rank}(Q_1\Pi V_2)$; the law is determinate iff this rank is zero.

## Expansion

- Stability requires $Q_2\Psi z_t+Q_2\Pi\eta_t=0$; its general solution is a particular solution plus an element of $\ker(Q_2\Pi)=\operatorname{range}(V_2)$.
- The Moore-Penrose particular solution is $-V_1D_{11}^{-1}U_1^{\top}Q_2\Psi z_t$, valid by the existence condition.
- The kernel component must be a martingale difference measurable at $t$, hence a linear function of $(z_t,\zeta_t)$ in the class with constant coefficients, giving $V_2(M_1z_t+M_\zeta\zeta_t)$.

## Depends on

- [Singular linear rational expectations system](singular-linear-re-system.md)
- [Stationary sunspot equilibrium](../../../macroeconomic-models/dynamic-and-stochastic-macroeconomics/macro-growth-and-fluctuation-theorems/olg-bubbles-and-dynamic-efficiency/stationary-sunspot-equilibrium.md)

## Proof depends on

- [Sims existence and uniqueness for linear RE models](sims-gensys-existence-uniqueness.md)

## Sources

- Thomas A. Lubik and Frank Schorfheide, Computing sunspot equilibria in linear rational expectations models, Journal of Economic Dynamics and Control 28(2), 273-285, 2003: [doi:10.1016/s0165-1889(02)00153-7](https://doi.org/10.1016/s0165-1889(02)00153-7)
